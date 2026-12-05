//! Resolution as a guide for critical instances.
//!
//! The refutation set is clausified with the variables of universal force
//! left free (`translate::lift`): a clause variable stands for an epsilon
//! term `eps x. ~A`, and the epsilon terms of existential force are the
//! Skolem terms. A resolution refutation of these clauses fixes, for every
//! input clause it uses, ground values of its variables. Each such value
//! `t` of a variable standing for `e` is the witness of the critical formula
//! `A(t) => A(e)`; outer variables first, the critical formulas instantiate
//! the input formula just as the refutation instantiates its clauses.
//! The proof is therefore still a set of critical formulas, checked by the
//! SAT solver and certified like any other.
//!
//! Two calculi are available. *Positive resolution with selection*: a
//! clause with a negative literal has one of them selected (the heaviest),
//! and only resolves on it, with a clause without negative literals
//! (decomposed hyperresolution); clauses without negative literals are
//! factored. It works forward from the axioms. When every input clause is
//! Horn, the steps are not decomposed: positive hyperresolution resolves
//! all the negative literals of an input clause (the nucleus) at once, so
//! every derived clause is positive. *Set of support*: binary
//! resolution and factoring on any literal, where every inference has a
//! parent that descends from the conjecture; the other clauses start out
//! processed. It works backward from the goal, and is complete when the
//! axioms are satisfiable.
//!
//! Given-clause loop as in Prover9: the input clauses first, then in every
//! nine picks the oldest clause once, the lightest negative clause four
//! times and the lightest other clause four times. Forward subsumption and
//! unit deletion. Derived clauses heavier than the weight limit are
//! dropped, and so are those that find the waiting set full, unless they
//! are lighter than its heaviest clause, which they displace. Input
//! clauses never are. So saturation does not mean satisfiability.

use crate::dtree::DTree;
use crate::index::{fingerprint, fingerprint_by, Index};
use crate::store::{AtomId, FId, FNode, Store, SymId, TermId, TermNode};
use crate::translate::Lifted;
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BinaryHeap, VecDeque};
use std::time::Instant;

/// A literal: an atom and its sign (`true` is positive).
pub type Lit = (AtomId, bool);

const NONE: u32 = u32::MAX;

enum From {
    /// A clause of input formula `input`; clause variable `i` is the
    /// variable `vmap[i]` of the lifted formula.
    Input { input: u32, vmap: Box<[u32]> },
    /// Derived from parents; each parent comes with the images of its
    /// variables, as terms over the variables of this clause.
    Infer { parents: Vec<(u32, Img)>, subst: Option<Box<Subst>> },
}

/// The images of a parent's variables.
enum Img {
    Terms(Box<[TermId]>),
    /// Built only for a proof, from bank `b` of the inference's `subst`:
    /// most derived clauses are never part of one.
    Bank(u8),
}

/// A derived clause of a refutation, for a proof with lemmas (see
/// `refutation`).
pub struct DagNode {
    /// Its literals, over the variables `0..nvars`; a variable that occurs
    /// in none is one the refutation leaves open.
    pub lits: Vec<Lit>,
    pub nvars: u32,
    /// Its parents, each with the images of its variables as terms over the
    /// variables of this clause (and others, left open by the refutation).
    pub parents: Vec<(DagParent, Vec<TermId>)>,
}

pub enum DagParent {
    /// A clause of input formula `input`: its variable `i` is the variable
    /// `vmap[i]` of the lifted formula.
    Input { input: u32, vmap: Box<[u32]> },
    /// An earlier node.
    Derived(usize),
}

/// A derived clause behind a lemma of `mix` (see `derivation`).
pub struct LemmaNode {
    pub id: u32,
    pub lits: Vec<Lit>,
    /// Its parents, each with the images of its variables as terms over the
    /// variables of this clause (and others, left open).
    pub parents: Vec<(LemmaParent, Vec<TermId>)>,
}

pub enum LemmaParent {
    /// A clause of input formula `input` (as in `DagParent`).
    Input { input: u32, vmap: Box<[u32]> },
    /// A derived clause, by its number.
    Clause(u32),
}

/// The substitution of an inference: the bindings of its banks, and the
/// names given to the variables of the derived clause.
struct Subst {
    banks: Box<[Box<[Option<(TermId, u8)>]>]>,
    names: Box<[((u32, u8), u32)]>,
}

struct Clause {
    lits: Box<[Lit]>,
    nvars: u32,
    weight: u32,
    /// Predicates with signs and function symbols present, hashed to bits:
    /// a clause can only subsume clauses whose mask contains its own.
    mask: u64,
    /// The selected (negative) literal, or `NONE` for a clause without
    /// negative literals.
    sel: u32,
    from: From,
    active: bool,
}

#[derive(Default, Debug)]
pub struct ResStats {
    /// Hyperresolution (Horn input) rather than binary steps.
    pub hyper: bool,
    pub input: usize,
    pub given: usize,
    pub generated: usize,
    pub kept: usize,
    pub subsumed: usize,
    pub deleted_lits: usize,
    pub too_heavy: usize,
    /// Dropped because the waiting set was full, and displaced from it.
    pub limit_deleted: usize,
    pub displaced: usize,
    /// Subsumption and unit deletion candidates tested, and the literal
    /// matches the subsumption tests tried (one test can backtrack through
    /// thousands).
    pub sub_tests: usize,
    pub sub_steps: usize,
    pub unit_tests: usize,
    /// Resolution partners tried, and unified.
    pub res_tries: usize,
    pub res_unified: usize,
    /// Time (µs) spent keeping clauses: all of it, unit deletion, forward
    /// subsumption.
    pub us_add: u64,
    pub us_unit_del: u64,
    pub us_subsume: u64,
    /// Time (µs) spent building hyperresolvents (with their keeping).
    pub us_emit: u64,
    /// `mix`: clauses hinted by the SAT model, and hinted clauses given.
    pub hints: usize,
    pub hint_given: usize,
}

pub enum Status {
    Running,
    /// The empty clause was derived.
    Refuted,
    /// No clause left to process (incomplete: heavy clauses are dropped).
    Saturated,
}

pub struct Prover {
    clauses: Vec<Clause>,
    /// What the atoms `$defN` of the clausal form stand for.
    defs: Defs,
    /// Waiting (passive) clauses: the input ones, all by age, negative
    /// ones by weight, the others by weight. Entries of clauses that are no
    /// longer waiting are skipped.
    inputs: VecDeque<u32>,
    fifo: VecDeque<u32>,
    neg: BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
    other: BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
    picks: u64,
    /// Waiting derived clauses: how many, and by weight.
    waiting: usize,
    buckets: Vec<Vec<u32>>,
    heaviest: usize,
    limit: usize,
    max_weight: u32,
    /// Literals that inferences use: the literals of active clauses without
    /// negative literals, and the selected literals of active clauses.
    act: FxHashMap<(SymId, bool), Index>,
    slots: Vec<(u32, u32)>,
    /// Unit clauses, for unit deletion (instances), and for unit conflicts
    /// (unifiable).
    units: FxHashMap<(SymId, bool), DTree>,
    unit_fp: FxHashMap<(SymId, bool), Index>,
    /// All kept clauses, by their heaviest literal, for subsumption.
    subs: FxHashMap<(SymId, bool), DTree>,
    /// Set of support instead of positive resolution with selection.
    sos: bool,
    /// Positive hyperresolution (Horn problems, not `sos`): the negative
    /// literals of the nuclei, indexed (slots into `nslots`).
    hyper: bool,
    nuc: FxHashMap<SymId, Index>,
    nslots: Vec<(u32, u32)>,
    u: Unifier,
    /// For unit conflicts, which `add` checks in the middle of inferences
    /// that use `u`.
    uc: Unifier,
    empty: Option<u32>,
    pub stats: ResStats,
    cand: Vec<u32>,
    // buffers for matching
    mbind: Vec<Option<TermId>>,
    mtrail: Vec<u32>,
    mused: Vec<bool>,
    /// `mix`: waiting clauses the SAT model makes false, lightest first;
    /// one pick in every `hint_every` takes from them (0: never).
    hint: BinaryHeap<std::cmp::Reverse<(u32, u32)>>,
    hinted: Vec<bool>,
    hint_every: u64,
    hint_picks: u64,
    /// Inferences of given clauses not made yet, and the hyperresolution
    /// in progress; where `drive` stops (work, time), and a counter for
    /// reading the clock.
    tasks: VecDeque<Task>,
    job: Option<HyperJob>,
    stop_work: u64,
    stop_at: Option<Instant>,
    ticks: u32,
}

/// An inference queued by `given`.
#[derive(Clone, Copy)]
enum Task {
    /// Clause, literals `i < j`.
    Factor(u32, u32, u32),
    /// Clause, literal, partner, literal.
    Resolve(u32, u32, u32, u32),
    /// Given clause, literal, nucleus, literal.
    Hyper(u32, u32, u32, u32),
}

/// A hyperresolution in progress (`hyper_start`): literal `i` of `g` with
/// literal `k` of nucleus `n`, and the satellites tried so far for the
/// other negative literals `todo` of the nucleus.
struct HyperJob {
    g: u32,
    i: u32,
    n: u32,
    k: u32,
    nl: Box<[Lit]>,
    todo: Box<[u32]>,
    /// Per depth: the candidates and how many were tried. Below the top
    /// frame, the chosen candidate is the last one tried.
    frames: Vec<(Vec<(u32, u32)>, usize)>,
}

impl HyperJob {
    fn chosen(&self, d: usize) -> (u32, u32) {
        let f = &self.frames[d];
        f.0[f.1 - 1]
    }
}

/// A clause of the clausal form of a lifted input formula, its variables
/// numbered `0..nvars` in order of occurrence: variable `k` is the lifted
/// variable `vmap[k]` of input formula `input`.
pub struct InputClause {
    pub lits: Vec<Lit>,
    pub nvars: u32,
    pub input: u32,
    pub vmap: Box<[u32]>,
    pub goal: bool,
}

/// The clauses of the lifted input formulas.
pub fn clausify(st: &mut Store, inputs: &[Lifted]) -> Vec<InputClause> {
    clausify_defs(st, inputs).0
}

/// The definitions of the atoms `$defN(vars)` that the clausal form
/// introduces: by predicate, the variables and the formula it stands for.
pub type Defs = FxHashMap<SymId, (Box<[u32]>, FId)>;

/// `clausify`, and the definitions of the atoms it introduced.
pub fn clausify_defs(st: &mut Store, inputs: &[Lifted]) -> (Vec<InputClause>, Defs) {
    let (cs, defs, _) = clausify_defs_from(st, inputs, 0);
    (cs, defs)
}

/// `clausify_defs`, numbering the new atoms from `$def{start}` on; also the
/// number after the last one.
pub fn clausify_defs_from(st: &mut Store, inputs: &[Lifted], start: usize) -> (Vec<InputClause>, Defs, usize) {
    let mut defs = start;
    let mut all = Vec::new();
    let mut bodies = Defs::default();
    for (i, l) in inputs.iter().enumerate() {
        let mut cnf = Cnf { st, defs, extra: Vec::new(), bodies: &mut bodies };
        let mut cs = cnf.clauses(l.lifted, true);
        cs.extend(std::mem::take(&mut cnf.extra));
        defs = cnf.defs;
        for c in cs {
            // number the variables in order of occurrence
            let mut vars = Vec::new();
            let mut seen = FxHashSet::default();
            for &(a, _) in &c {
                for &t in st.atoms[a as usize].args.clone().iter() {
                    collect_vars(st, t, &mut vars, &mut seen);
                }
            }
            // (substitution is simultaneous: no capture)
            let targets: Vec<TermId> = (0..vars.len() as u32).map(|k| st.var(k)).collect();
            let map: FxHashMap<u32, TermId> = vars.iter().zip(targets.iter()).map(|(&v, &t)| (v, t)).collect();
            let env = |v: u32| map.get(&v).copied();
            let mut memo = FxHashMap::default();
            let lits: Vec<Lit> = c.into_iter().map(|(a, s)| (st.subst_atom(a, &env, &mut memo), s)).collect();
            if std::env::var_os("EPIC_RES_DEBUG").is_some() {
                let txt: Vec<String> = lits.iter().map(|&(a, s)| format!("{}{}", if s { "" } else { "~" }, st.show_atom(a))).collect();
                eprintln!("% input clause from {}: {}", i, txt.join(" | "));
            }
            all.push(InputClause { lits, nvars: vars.len() as u32, input: i as u32, vmap: vars.into_boxed_slice(), goal: l.goal });
        }
    }
    (all, bodies, defs)
}

/// `f` with every atom `$defN(args)` replaced by what it stands for.
pub fn expand_defs(st: &mut Store, defs: &Defs, f: FId, memo: &mut FxHashMap<FId, FId>) -> FId {
    if defs.is_empty() {
        return f;
    }
    if let Some(&r) = memo.get(&f) {
        return r;
    }
    let r = match st.forms[f as usize].clone() {
        FNode::True | FNode::False => f,
        FNode::Atom(a) => match defs.get(&st.atoms[a as usize].pred) {
            None => f,
            Some((vars, body)) => {
                let args = st.atoms[a as usize].args.clone();
                let map: FxHashMap<u32, TermId> = vars.iter().copied().zip(args.iter().copied()).collect();
                let env = |v: u32| map.get(&v).copied();
                let inst = st.subst_form(*body, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
                expand_defs(st, defs, inst, memo)
            }
        },
        FNode::Not(a) => {
            let x = expand_defs(st, defs, a, memo);
            st.f_not(x)
        }
        FNode::And(xs) | FNode::Or(xs) => {
            let ys: Vec<FId> = xs.iter().map(|&x| expand_defs(st, defs, x, memo)).collect();
            if matches!(st.forms[f as usize], FNode::And(_)) {
                st.f_and(ys)
            } else {
                st.f_or(ys)
            }
        }
        FNode::Imp(a, b) => {
            let (x, y) = (expand_defs(st, defs, a, memo), expand_defs(st, defs, b, memo));
            st.f_imp(x, y)
        }
        FNode::Iff(a, b) => {
            let (x, y) = (expand_defs(st, defs, a, memo), expand_defs(st, defs, b, memo));
            st.f_iff(x, y)
        }
    };
    memo.insert(f, r);
    r
}

/// The disjunction of the literals.
pub fn clause_form(st: &mut Store, lits: &[Lit]) -> FId {
    let ls: Vec<FId> = lits
        .iter()
        .map(|&(a, s)| {
            let x = st.f_atom(a);
            if s {
                x
            } else {
                st.f_not(x)
            }
        })
        .collect();
    st.f_or(ls)
}

// ---- clausal normal form

/// Clause sets above this size are named by a definition when they would be
/// multiplied out.
const NAME_ABOVE: usize = 16;

struct Cnf<'a> {
    st: &'a mut Store,
    defs: usize,
    /// Definition clauses produced on the way.
    extra: Vec<Vec<Lit>>,
    /// What each definition stands for.
    bodies: &'a mut Defs,
}

impl<'a> Cnf<'a> {
    fn clauses(&mut self, f: FId, pos: bool) -> Vec<Vec<Lit>> {
        match self.st.forms[f as usize].clone() {
            FNode::True => {
                if pos {
                    vec![]
                } else {
                    vec![vec![]]
                }
            }
            FNode::False => {
                if pos {
                    vec![vec![]]
                } else {
                    vec![]
                }
            }
            FNode::Atom(a) => vec![vec![(a, pos)]],
            FNode::Not(a) => self.clauses(a, !pos),
            FNode::And(xs) => {
                if pos {
                    xs.iter().flat_map(|&x| self.clauses(x, true)).collect()
                } else {
                    self.product(xs.iter().map(|&x| (x, false)).collect())
                }
            }
            FNode::Or(xs) => {
                if pos {
                    self.product(xs.iter().map(|&x| (x, true)).collect())
                } else {
                    xs.iter().flat_map(|&x| self.clauses(x, false)).collect()
                }
            }
            FNode::Imp(a, b) => {
                if pos {
                    self.product(vec![(a, false), (b, true)])
                } else {
                    let mut v = self.clauses(a, true);
                    v.extend(self.clauses(b, false));
                    v
                }
            }
            FNode::Iff(a, b) => {
                // not produced by `lift`, but harmless
                let (na, nb) = (self.st.f_not(a), self.st.f_not(b));
                let x = self.st.f_or(vec![na, b]);
                let y = self.st.f_or(vec![a, nb]);
                let g = self.st.f_and(vec![x, y]);
                self.clauses(g, pos)
            }
        }
    }

    /// The clauses of a disjunction of the parts (formula, polarity).
    fn product(&mut self, parts: Vec<(FId, bool)>) -> Vec<Vec<Lit>> {
        let mut acc: Vec<Vec<Lit>> = vec![vec![]];
        for (f, pos) in parts {
            let mut cs = self.clauses(f, pos);
            if cs.is_empty() {
                return vec![]; // a true disjunct
            }
            if acc.len() * cs.len() > NAME_ABOVE && cs.len() > 1 {
                cs = vec![vec![self.name(cs)]];
            }
            if acc.len() * cs.len() > NAME_ABOVE && acc.len() > 1 {
                acc = vec![vec![self.name(acc)]];
            }
            let mut next = Vec::with_capacity(acc.len() * cs.len());
            for a in &acc {
                for c in &cs {
                    let mut x = a.clone();
                    x.extend_from_slice(c);
                    next.push(x);
                }
            }
            acc = next;
        }
        acc
    }

    /// A new atom `d(vars)` that implies the conjunction of `cs`.
    fn name(&mut self, cs: Vec<Vec<Lit>>) -> Lit {
        let mut vars = Vec::new();
        let mut seen = FxHashSet::default();
        for c in &cs {
            for &(a, _) in c {
                for &t in self.st.atoms[a as usize].args.clone().iter() {
                    collect_vars(self.st, t, &mut vars, &mut seen);
                }
            }
        }
        let p = self.st.sym(&format!("$def{}", self.defs), vars.len() as u32, true);
        self.defs += 1;
        let conj: Vec<FId> = cs.iter().map(|c| clause_form(self.st, c)).collect();
        let body = self.st.f_and(conj);
        self.bodies.insert(p, (vars.clone().into_boxed_slice(), body));
        let args: Vec<TermId> = vars.iter().map(|&v| self.st.var(v)).collect();
        let d = self.st.atom(p, args);
        for mut c in cs {
            c.push((d, false));
            self.extra.push(c);
        }
        (d, true)
    }
}

fn collect_vars(st: &Store, t: TermId, out: &mut Vec<u32>, seen: &mut FxHashSet<TermId>) {
    if st.is_ground(t) || !seen.insert(t) {
        return;
    }
    match &st.terms[t as usize].node {
        TermNode::Var(v) => {
            if !out.contains(v) {
                out.push(*v)
            }
        }
        TermNode::App(_, args) => {
            for &a in args.iter() {
                collect_vars(st, a, out, seen);
            }
        }
    }
}

// ---- matching

fn match_term(st: &Store, p: TermId, t: TermId, bind: &mut [Option<TermId>], trail: &mut Vec<u32>) -> bool {
    if st.is_ground(p) {
        return p == t;
    }
    match &st.terms[p as usize].node {
        TermNode::Var(v) => match bind[*v as usize] {
            Some(x) => x == t,
            None => {
                bind[*v as usize] = Some(t);
                trail.push(*v);
                true
            }
        },
        TermNode::App(f, args) => match &st.terms[t as usize].node {
            TermNode::App(g, targs) if f == g => {
                args.iter().zip(targs.iter()).all(|(&a, &b)| match_term(st, a, b, bind, trail))
            }
            _ => false,
        },
    }
}

pub(crate) fn match_atom(st: &Store, p: AtomId, t: AtomId, bind: &mut [Option<TermId>], trail: &mut Vec<u32>) -> bool {
    let (pa, ta) = (&st.atoms[p as usize], &st.atoms[t as usize]);
    pa.pred == ta.pred && pa.args.iter().zip(ta.args.iter()).all(|(&a, &b)| match_term(st, a, b, bind, trail))
}

/// The instance of `t` under `bind`, looked up without creating terms:
/// `Err` if `t` has an unbound variable, `Ok(None)` if the store lacks it.
fn find_instance(st: &Store, t: TermId, bind: &[Option<TermId>]) -> Result<Option<TermId>, ()> {
    if st.is_ground(t) {
        return Ok(Some(t));
    }
    match &st.terms[t as usize].node {
        TermNode::Var(v) => bind[*v as usize].map(Some).ok_or(()),
        TermNode::App(f, args) => {
            let mut out = Vec::with_capacity(args.len());
            for &a in args.iter() {
                match find_instance(st, a, bind)? {
                    Some(x) => out.push(x),
                    None => return Ok(None),
                }
            }
            Ok(st.find_app(*f, &out))
        }
    }
}

/// The ground instance of atom `p` under `bind`, as for `find_instance`.
pub(crate) fn find_atom_instance(st: &Store, p: AtomId, bind: &[Option<TermId>]) -> Result<Option<AtomId>, ()> {
    let pa = &st.atoms[p as usize];
    let mut out = Vec::with_capacity(pa.args.len());
    for &a in pa.args.iter() {
        match find_instance(st, a, bind)? {
            Some(x) => out.push(x),
            None => return Ok(None),
        }
    }
    Ok(st.find_atom(pa.pred, &out))
}

fn undo(bind: &mut [Option<TermId>], trail: &mut Vec<u32>, to: usize) {
    while trail.len() > to {
        let v = trail.pop().unwrap();
        bind[v as usize] = None;
    }
}

/// Does `d` (with `dn` variables) subsume `c`? Each literal of `d` must
/// match a different literal of `c` (multiset subsumption): matching two of
/// them to one literal would merge literals, which this calculus only does
/// for clauses without negative literals, and loses completeness.
pub(crate) fn subsumes(
    st: &Store,
    d: &[Lit],
    dn: u32,
    c: &[Lit],
    bind: &mut Vec<Option<TermId>>,
    trail: &mut Vec<u32>,
    used: &mut Vec<bool>,
    steps: &mut usize,
) -> bool {
    if d.len() > c.len() {
        return false;
    }
    #[allow(clippy::too_many_arguments)]
    fn go(
        st: &Store,
        d: &[Lit],
        c: &[Lit],
        k: usize,
        used: &mut [bool],
        bind: &mut [Option<TermId>],
        trail: &mut Vec<u32>,
        steps: &mut usize,
    ) -> bool {
        if k == d.len() {
            return true;
        }
        let (da, ds) = d[k];
        for (i, &(ca, cs)) in c.iter().enumerate() {
            if cs != ds || used[i] {
                continue;
            }
            let mark = trail.len();
            *steps += 1;
            if match_atom(st, da, ca, bind, trail) {
                used[i] = true;
                if go(st, d, c, k + 1, used, bind, trail, steps) {
                    return true;
                }
                used[i] = false;
            }
            undo(bind, trail, mark);
        }
        false
    }
    bind.clear();
    bind.resize(dn as usize, None);
    trail.clear();
    used.clear();
    used.resize(c.len(), false);
    go(st, d, c, 0, used, bind, trail, steps)
}

pub(crate) fn term_mask(st: &Store, t: TermId, m: &mut u64) {
    if let TermNode::App(f, args) = &st.terms[t as usize].node {
        *m |= 1u64 << (32 + f % 32);
        for &a in args.iter() {
            term_mask(st, a, m);
        }
    }
}

pub(crate) fn clause_mask(st: &Store, lits: &[Lit]) -> u64 {
    let mut m = 0u64;
    for &(a, s) in lits {
        let info = &st.atoms[a as usize];
        m |= 1u64 << ((info.pred * 2 + s as u32) % 32);
        for &t in info.args.iter() {
            term_mask(st, t, &mut m);
        }
    }
    m
}

/// The first entry of a queue whose clause is still waiting.
fn pop_live<Q>(clauses: &[Clause], mut pop: impl FnMut(&mut Q) -> Option<u32>, q: &mut Q) -> Option<u32> {
    while let Some(c) = pop(q) {
        if !clauses[c as usize].active {
            return Some(c);
        }
    }
    None
}

fn lit_weight(st: &Store, a: AtomId) -> u32 {
    st.atoms[a as usize].args.iter().fold(1u32, |w, &t| w.saturating_add(st.terms[t as usize].weight))
}

impl Prover {
    /// Clausify the lifted input formulas.
    pub fn new(st: &mut Store, inputs: &[Lifted], max_weight: u32, limit: usize, sos: bool) -> Self {
        let mut p = Prover {
            clauses: Vec::new(),
            defs: Defs::default(),
            inputs: VecDeque::new(),
            fifo: VecDeque::new(),
            neg: BinaryHeap::new(),
            other: BinaryHeap::new(),
            picks: 0,
            waiting: 0,
            buckets: vec![Vec::new(); max_weight as usize + 1],
            heaviest: 0,
            limit,
            max_weight,
            act: FxHashMap::default(),
            slots: Vec::new(),
            units: FxHashMap::default(),
            unit_fp: FxHashMap::default(),
            subs: FxHashMap::default(),
            sos,
            hyper: false,
            nuc: FxHashMap::default(),
            nslots: Vec::new(),
            u: Unifier::default(),
            uc: Unifier::default(),
            empty: None,
            stats: ResStats::default(),
            cand: Vec::new(),
            mbind: Vec::new(),
            mtrail: Vec::new(),
            mused: Vec::new(),
            hint: BinaryHeap::new(),
            hinted: Vec::new(),
            hint_every: 0,
            hint_picks: 0,
            tasks: VecDeque::new(),
            job: None,
            stop_work: u64::MAX,
            stop_at: None,
            ticks: 0,
        };
        let (clauses, defs) = clausify_defs(st, inputs);
        p.defs = defs;
        let all: Vec<(Vec<Lit>, u32, From, bool)> = clauses
            .into_iter()
            .map(|c| (c.lits, c.nvars, From::Input { input: c.input, vmap: c.vmap }, c.goal))
            .collect();
        p.stats.input = all.len();
        let horn = all.iter().all(|(lits, ..)| {
            let tautology = lits.iter().any(|&(a, s)| s && lits.contains(&(a, false)));
            tautology || lits.iter().filter(|l| l.1).count() <= 1
        });
        p.hyper = !sos && horn;
        p.stats.hyper = p.hyper;
        for (lits, nvars, from, goal) in all {
            let kept = p.add(st, lits, nvars, from);
            if p.empty.is_some() {
                return p;
            }
            let Some(id) = kept else { continue };
            if sos && !goal {
                p.activate(st, id);
            }
            if p.hyper && p.clauses[id as usize].lits.iter().any(|l| !l.1) {
                // a nucleus: processed from the start, never given
                p.clauses[id as usize].active = true;
                let lits = p.clauses[id as usize].lits.clone();
                for (k, &(a, s)) in lits.iter().enumerate() {
                    if !s {
                        let slot = p.nslots.len() as u32;
                        p.nslots.push((id, k as u32));
                        let pred = st.atoms[a as usize].pred;
                        let fp = fingerprint(st, &st.atoms[a as usize].args);
                        p.nuc.entry(pred).or_insert_with(Index::new).insert(&fp, slot);
                    }
                }
            }
        }
        p
    }


    /// Simplify and keep a new clause; its number if it is kept.
    fn add(&mut self, st: &mut Store, lits: Vec<Lit>, nvars: u32, from: From) -> Option<u32> {
        let t0 = Instant::now();
        let r = self.add_timed(st, lits, nvars, from);
        self.stats.us_add += t0.elapsed().as_micros() as u64;
        r
    }

    fn add_timed(&mut self, st: &mut Store, mut lits: Vec<Lit>, nvars: u32, from: From) -> Option<u32> {
        self.stats.generated += 1;
        // duplicates and tautologies
        let mut i = 0;
        while i < lits.len() {
            if lits[..i].contains(&lits[i]) {
                lits.remove(i);
                continue;
            }
            if lits[..i].contains(&(lits[i].0, !lits[i].1)) {
                return None;
            }
            i += 1;
        }
        let weight = lits.iter().fold(0u32, |w, &(a, _)| w.saturating_add(lit_weight(st, a)));
        if weight > self.max_weight && !matches!(from, From::Input { .. }) {
            self.stats.too_heavy += 1;
            return None;
        }
        // unit deletion: a literal whose complement is an instance of a unit
        let t1 = Instant::now();
        let mut from = from;
        let mut k = 0;
        while k < lits.len() {
            let (a, s) = lits[k];
            let pred = st.atoms[a as usize].pred;
            let mut hit = None;
            if let Some(idx) = self.units.get_mut(&(pred, !s)) {
                self.cand.clear();
                idx.generalizations(st, &st.atoms[a as usize].args, &mut self.cand);
                for &uc in &self.cand {
                    self.stats.unit_tests += 1;
                    let unit = &self.clauses[uc as usize];
                    self.mbind.clear();
                    self.mbind.resize(unit.nvars as usize, None);
                    self.mtrail.clear();
                    if match_atom(st, unit.lits[0].0, a, &mut self.mbind, &mut self.mtrail) {
                        let img: Box<[TermId]> = self.mbind.iter().map(|b| b.unwrap_or(TermId::MAX)).collect();
                        hit = Some((uc, img));
                        break;
                    }
                }
            }
            match hit {
                Some((uc, img)) => {
                    lits.remove(k);
                    self.stats.deleted_lits += 1;
                    // unbound unit variables (none in practice) are grounded later
                    let img = img.iter().map(|&t| if t == TermId::MAX { st.var(nvars) } else { t }).collect();
                    from = match from {
                        From::Infer { mut parents, subst } => {
                            parents.push((uc, Img::Terms(img)));
                            From::Infer { parents, subst }
                        }
                        f @ From::Input { .. } => {
                            // an input clause simplified: keep it as an inference
                            let id = self.push_raw(st, lits.clone(), nvars, f, true);
                            let ident: Box<[TermId]> = (0..nvars).map(|v| st.var(v)).collect();
                            From::Infer { parents: vec![(id, Img::Terms(ident)), (uc, Img::Terms(img))], subst: None }
                        }
                    };
                }
                None => k += 1,
            }
        }
        self.stats.us_unit_del += t1.elapsed().as_micros() as u64;
        if lits.is_empty() {
            let id = self.push_raw(st, lits, nvars, from, true);
            self.empty = Some(id);
            return None;
        }
        let weight = lits.iter().fold(0u32, |w, &(a, _)| w.saturating_add(lit_weight(st, a)));
        // a full waiting set only takes clauses lighter than its heaviest
        let input = matches!(from, From::Input { .. });
        let full = !input && self.limit > 0 && self.waiting >= self.limit;
        if full && weight as usize >= self.heaviest_waiting() {
            self.stats.limit_deleted += 1;
            return None;
        }
        // forward subsumption
        let t2 = Instant::now();
        let mask = clause_mask(st, &lits);
        for &(a, s) in &lits {
            let pred = st.atoms[a as usize].pred;
            if let Some(idx) = self.subs.get_mut(&(pred, s)) {
                self.cand.clear();
                idx.generalizations(st, &st.atoms[a as usize].args, &mut self.cand);
                for &d in &self.cand {
                    let dc = &self.clauses[d as usize];
                    if dc.weight > weight || dc.lits.len() > lits.len() || dc.mask & !mask != 0 {
                        continue;
                    }
                    self.stats.sub_tests += 1;
                    if subsumes(st, &dc.lits, dc.nvars, &lits, &mut self.mbind, &mut self.mtrail, &mut self.mused, &mut self.stats.sub_steps) {
                        self.stats.subsumed += 1;
                        return None;
                    }
                }
            }
        }
        self.stats.us_subsume += t2.elapsed().as_micros() as u64;
        let id = self.push_raw(st, lits, nvars, from, false);
        self.stats.kept += 1;
        if std::env::var_os("EPIC_RES_DEBUG").is_some() {
            eprintln!("%   kept {}", self.show(st, id));
        }
        if full {
            self.displace();
        }
        let c = &self.clauses[id as usize];
        if input {
            self.inputs.push_back(id);
        } else {
            self.fifo.push_back(id);
            if c.lits.iter().all(|l| !l.1) {
                self.neg.push(std::cmp::Reverse((c.weight, id)));
            } else {
                self.other.push(std::cmp::Reverse((c.weight, id)));
            }
            self.waiting += 1;
            let w = (c.weight as usize).min(self.buckets.len() - 1);
            self.buckets[w].push(id);
            self.heaviest = self.heaviest.max(w);
        }
        // index by the heaviest literal
        let key = c.lits.iter().copied().max_by_key(|&(a, _)| lit_weight(st, a)).unwrap();
        let pred = st.atoms[key.0 as usize].pred;
        let args = &st.atoms[key.0 as usize].args;
        self.subs.entry((pred, key.1)).or_insert_with(DTree::new).insert(st, args, id);
        if c.lits.len() == 1 {
            self.units.entry((pred, key.1)).or_insert_with(DTree::new).insert(st, args, id);
            let fp = fingerprint(st, args);
            self.unit_conflict(st, id, &fp);
            self.unit_fp.entry((pred, key.1)).or_insert_with(Index::new).insert(&fp, id);
        }
        Some(id)
    }

    /// A new unit clause against the complementary units it unifies with:
    /// the empty clause at once, without waiting for either to be given.
    fn unit_conflict(&mut self, st: &mut Store, id: u32, fp: &crate::index::Fingerprint) {
        let (a, s) = self.clauses[id as usize].lits[0];
        let pred = st.atoms[a as usize].pred;
        let Some(idx) = self.unit_fp.get(&(pred, !s)) else { return };
        self.cand.clear();
        idx.unifiable(fp, &mut self.cand);
        let cands = std::mem::take(&mut self.cand);
        for &u in &cands {
            let (na, nb) = (self.clauses[id as usize].nvars as usize, self.clauses[u as usize].nvars as usize);
            self.uc.reset(na, nb);
            let b = self.clauses[u as usize].lits[0].0;
            let (x, y) = (st.atoms[a as usize].args.clone(), st.atoms[b as usize].args.clone());
            if !x.iter().zip(y.iter()).all(|(&x, &y)| self.uc.unify(st, x, 0, y, 1)) {
                continue;
            }
            let mut names = FxHashMap::default();
            let mut image = |c: u32, bank: u8, n: usize, st: &mut Store| -> (u32, Img) {
                let img = (0..n as u32)
                    .map(|v| {
                        let t = st.var(v);
                        self.uc.resolve(st, t, bank, &mut names)
                    })
                    .collect();
                (c, Img::Terms(img))
            };
            let parents = vec![image(id, 0, na, st), image(u, 1, nb, st)];
            let nvars = names.len() as u32;
            let e = self.push_raw(st, Vec::new(), nvars, From::Infer { parents, subst: None }, true);
            self.empty = Some(e);
            break;
        }
        self.cand = cands;
    }

    /// Make a clause processed without inferences (set of support: the
    /// clauses that do not descend from the goal).
    fn activate(&mut self, st: &Store, c: u32) {
        self.clauses[c as usize].active = true;
        let lits = self.clauses[c as usize].lits.clone();
        for (i, &(a, s)) in lits.iter().enumerate() {
            self.index_lit(st, c, i as u32, a, s);
        }
    }

    /// Store a clause (dead clauses are only kept for proofs).
    fn push_raw(&mut self, st: &Store, lits: Vec<Lit>, nvars: u32, from: From, dead: bool) -> u32 {
        let weight = lits.iter().fold(0u32, |w, &(a, _)| w.saturating_add(lit_weight(st, a)));
        let sel = lits
            .iter()
            .enumerate()
            .filter(|(_, l)| !l.1)
            .max_by_key(|(_, l)| lit_weight(st, l.0))
            .map_or(NONE, |(i, _)| i as u32);
        let id = self.clauses.len() as u32;
        let mask = clause_mask(st, &lits);
        self.clauses.push(Clause { lits: lits.into_boxed_slice(), nvars, weight, mask, sel, from, active: dead });
        id
    }

    /// The weight of the heaviest waiting derived clause.
    fn heaviest_waiting(&mut self) -> usize {
        loop {
            let b = &mut self.buckets[self.heaviest];
            while let Some(&c) = b.last() {
                if self.clauses[c as usize].active {
                    b.pop();
                } else {
                    return self.heaviest;
                }
            }
            if self.heaviest == 0 {
                return 0;
            }
            self.heaviest -= 1;
        }
    }

    /// Drop a heaviest waiting derived clause.
    fn displace(&mut self) {
        let w = self.heaviest_waiting();
        if let Some(c) = self.buckets[w].pop() {
            self.clauses[c as usize].active = true; // never given
            self.waiting -= 1;
            self.stats.displaced += 1;
        }
    }

    fn pick(&mut self) -> Option<u32> {
        while let Some(c) = self.inputs.pop_front() {
            if !self.clauses[c as usize].active {
                return Some(c);
            }
        }
        if self.hint_every > 0 && !self.hint.is_empty() {
            self.hint_picks += 1;
            if self.hint_picks % self.hint_every == 0 {
                if let Some(c) = pop_live(&self.clauses, |q| q.pop().map(|r| r.0 .1), &mut self.hint) {
                    self.waiting -= 1;
                    self.stats.hint_given += 1;
                    return Some(c);
                }
            }
        }
        for _ in 0..9 {
            let part = self.picks % 9;
            self.picks += 1;
            let c = if part == 0 {
                pop_live(&self.clauses, |q| q.pop_front(), &mut self.fifo)
            } else if part <= 4 {
                pop_live(&self.clauses, |q| q.pop().map(|r| r.0 .1), &mut self.neg)
            } else {
                pop_live(&self.clauses, |q| q.pop().map(|r| r.0 .1), &mut self.other)
            };
            if let Some(c) = c {
                self.waiting -= 1;
                return Some(c);
            }
        }
        None
    }

    /// Work done so far, in counted operations: unlike time, the same on
    /// every run (`mix` shares its time by it). A subsumption test counts
    /// one, plus one per 128 literal matches it backtracks through (fitted
    /// on 195 problems as `Search::model_work` was: the spread of work per
    /// millisecond is least then; SYN917+1 makes 423 matches per test).
    pub fn work(&self) -> u64 {
        let s = &self.stats;
        (s.generated + s.sub_tests + s.sub_steps / 128 + s.unit_tests + s.res_tries) as u64
    }

    /// As `run`, until `work` has grown by `budget` or the deadline.
    pub fn run_work(&mut self, st: &mut Store, budget: u64, deadline: Option<Instant>) -> Status {
        let end = self.work().saturating_add(budget);
        self.drive(st, end, deadline)
    }

    /// Process given clauses until `until`, a refutation, or saturation.
    pub fn run(&mut self, st: &mut Store, until: Instant) -> Status {
        self.drive(st, u64::MAX, Some(until))
    }

    /// The given-clause loop. A given clause only queues its inferences
    /// (`given`), which are made one at a time (`infer`): the loop can stop
    /// between two of them when the work or the time is up, and goes on
    /// from there at the next call. One given clause can take seconds.
    fn drive(&mut self, st: &mut Store, end: u64, deadline: Option<Instant>) -> Status {
        self.stop_work = end;
        self.stop_at = deadline;
        loop {
            if self.empty.is_some() {
                return Status::Refuted;
            }
            if self.work() >= end || deadline.map_or(false, |d| Instant::now() >= d) {
                return Status::Running;
            }
            if self.job.is_some() || !self.tasks.is_empty() {
                self.infer(st);
                continue;
            }
            let Some(g) = self.pick() else { return Status::Saturated };
            self.given(st, g);
        }
    }

    /// Whether `drive` must stop: the work is checked every time, the
    /// clock every few times.
    fn out_of_time(&mut self) -> bool {
        if self.work() >= self.stop_work {
            return true;
        }
        let Some(d) = self.stop_at else { return false };
        self.ticks = self.ticks.wrapping_add(1);
        self.ticks % 8 == 0 && Instant::now() >= d
    }

    /// Make queued inferences until none is left, a refutation, or the
    /// work or time is up.
    fn infer(&mut self, st: &mut Store) {
        loop {
            if self.job.is_some() {
                self.hyper_job(st);
                if self.job.is_some() || self.empty.is_some() {
                    return;
                }
            }
            let Some(t) = self.tasks.pop_front() else { return };
            match t {
                Task::Factor(c, i, j) => self.factor(st, c, i as usize, j as usize),
                Task::Resolve(a, i, b, j) => self.resolve(st, a, i as usize, b, j as usize),
                Task::Hyper(g, i, n, k) => self.hyper_start(st, g, i, n, k),
            }
            if self.empty.is_some() || self.out_of_time() {
                return;
            }
        }
    }

    fn show(&self, st: &Store, c: u32) -> String {
        let cl = &self.clauses[c as usize];
        let txt: Vec<String> = cl
            .lits
            .iter()
            .enumerate()
            .map(|(k, &(a, s))| format!("{}{}{}", if k as u32 == cl.sel { "*" } else { "" }, if s { "" } else { "~" }, st.show_atom(a)))
            .collect();
        format!("[{}] {}", c, txt.join(" | "))
    }

    /// Make `g` active: index its literals and queue its inferences with
    /// the active clauses (the partners are those active now, `g` included
    /// where it may be its own partner).
    fn given(&mut self, st: &mut Store, g: u32) {
        if std::env::var_os("EPIC_RES_DEBUG").is_some() {
            eprintln!("% given {}", self.show(st, g));
        }
        self.stats.given += 1;
        self.clauses[g as usize].active = true;
        let sel = self.clauses[g as usize].sel;
        let lits = self.clauses[g as usize].lits.clone();
        if self.hyper {
            // as a satellite of every nucleus literal it may unify with
            for (i, &(a, _)) in lits.iter().enumerate() {
                self.index_lit(st, g, i as u32, a, true);
            }
            self.queue_factors(st, g, &lits);
            for (i, &(a, _)) in lits.iter().enumerate() {
                let pred = st.atoms[a as usize].pred;
                let Some(idx) = self.nuc.get(&pred) else { continue };
                self.cand.clear();
                idx.unifiable(&fingerprint(st, &st.atoms[a as usize].args), &mut self.cand);
                for &s in &self.cand {
                    let (n, k) = self.nslots[s as usize];
                    self.tasks.push_back(Task::Hyper(g, i as u32, n, k));
                }
            }
        } else if self.sos {
            // any literal, the clause itself included
            for (i, &(a, s)) in lits.iter().enumerate() {
                self.index_lit(st, g, i as u32, a, s);
            }
            self.queue_factors(st, g, &lits);
            for (i, &(a, s)) in lits.iter().enumerate() {
                for (c, j) in self.partners(st, a, !s) {
                    self.tasks.push_back(Task::Resolve(g, i as u32, c, j));
                }
            }
        } else if sel == NONE {
            // against the selected literals of active clauses
            self.queue_factors(st, g, &lits);
            for (i, &(a, _)) in lits.iter().enumerate() {
                for (c, j) in self.partners(st, a, false) {
                    self.tasks.push_back(Task::Resolve(g, i as u32, c, j));
                }
            }
            for (i, &(a, _)) in lits.iter().enumerate() {
                self.index_lit(st, g, i as u32, a, true);
            }
        } else {
            let (a, _) = lits[sel as usize];
            for (c, j) in self.partners(st, a, true) {
                self.tasks.push_back(Task::Resolve(g, sel, c, j));
            }
            self.index_lit(st, g, sel, a, false);
        }
    }

    /// Queue the factors of `g`: pairs of literals of the same sign and
    /// predicate.
    fn queue_factors(&mut self, st: &Store, g: u32, lits: &[Lit]) {
        for i in 0..lits.len() {
            for j in i + 1..lits.len() {
                if lits[i].1 == lits[j].1 && st.atoms[lits[i].0 as usize].pred == st.atoms[lits[j].0 as usize].pred {
                    self.tasks.push_back(Task::Factor(g, i as u32, j as u32));
                }
            }
        }
    }

    /// Hyperresolution with literal `i` of given positive clause `g` as the
    /// satellite of literal `k` of nucleus `n`: the other negative literals
    /// of the nucleus are resolved with processed positive clauses, the
    /// given one included. The search for those satellites is `job`.
    fn hyper_start(&mut self, st: &mut Store, g: u32, i: u32, n: u32, k: u32) {
        self.stats.res_tries += 1;
        if !self.hyper_nucleus(st, g, i, n, k) {
            return;
        }
        let nl = self.clauses[n as usize].lits.clone();
        let todo: Box<[u32]> = (0..nl.len() as u32).filter(|&j| j != k && !nl[j as usize].1).collect();
        if todo.is_empty() {
            self.stats.res_unified += 1;
            self.emit_hyper(st, n, &nl, &[(g, i, 1)]);
            return;
        }
        let cands = self.hyper_cands(st, nl[todo[0] as usize].0);
        self.job = Some(HyperJob { g, i, n, k, nl, todo, frames: vec![(cands, 0)] });
    }

    /// Bind banks 0 (nucleus `n`) and 1 (clause `g`) by unifying literal
    /// `k` of the nucleus with literal `i` of `g`.
    fn hyper_nucleus(&mut self, st: &Store, g: u32, i: u32, n: u32, k: u32) -> bool {
        let (nn, gn) = (self.clauses[n as usize].nvars as usize, self.clauses[g as usize].nvars as usize);
        self.u.reset_banks(&[nn, gn]);
        let a = self.clauses[n as usize].lits[k as usize].0;
        let b = self.clauses[g as usize].lits[i as usize].0;
        let (x, y) = (&st.atoms[a as usize].args, &st.atoms[b as usize].args);
        x.iter().zip(y.iter()).all(|(&x, &y)| self.u.unify(st, x, 0, y, 1))
    }

    /// Processed positive literals that may unify with nucleus atom `a`
    /// (bank 0) under the current bindings.
    fn hyper_cands(&mut self, st: &Store, a: AtomId) -> Vec<(u32, u32)> {
        let pred = st.atoms[a as usize].pred;
        let Some(idx) = self.act.get(&(pred, true)) else { return Vec::new() };
        let u = &self.u;
        let fp = fingerprint_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b));
        self.cand.clear();
        idx.unifiable(&fp, &mut self.cand);
        self.cand.iter().map(|&s| self.slots[s as usize]).collect()
    }

    /// Unify nucleus atom `a` (bank 0) with literal `ci` of satellite `c`
    /// in bank `bank`.
    fn hyper_sat(&mut self, st: &Store, a: AtomId, bank: u8, c: u32, ci: u32) -> bool {
        self.u.set_bank(bank, self.clauses[c as usize].nvars as usize);
        let b = self.clauses[c as usize].lits[ci as usize].0;
        let (x, y) = (&st.atoms[a as usize].args, &st.atoms[b as usize].args);
        x.iter().zip(y.iter()).all(|(&x, &y)| self.u.unify(st, x, 0, y, bank))
    }

    /// Go on with the satellite search of `job`, depth first, until it
    /// ends, a refutation, or the work or time is up: then it stays in
    /// `job`, and its bindings are made again when it goes on.
    fn hyper_job(&mut self, st: &mut Store) {
        let mut job = self.job.take().unwrap();
        // the bindings of the nucleus and of the satellites chosen below
        // the top frame; the satellite of depth `d` is in bank `d + 2`
        let ok = self.hyper_nucleus(st, job.g, job.i, job.n, job.k);
        debug_assert!(ok);
        let mut marks = Vec::with_capacity(job.frames.len());
        for d in 0..job.frames.len() - 1 {
            let (c, ci) = job.chosen(d);
            marks.push(self.u.mark());
            let ok = self.hyper_sat(st, job.nl[job.todo[d] as usize].0, d as u8 + 2, c, ci);
            debug_assert!(ok);
        }
        loop {
            let d = job.frames.len() - 1;
            let top = &mut job.frames[d];
            if top.1 == top.0.len() {
                job.frames.pop();
                let Some(m) = marks.pop() else { return }; // done
                self.u.undo(m);
                continue;
            }
            let (c, ci) = top.0[top.1];
            top.1 += 1;
            self.stats.res_tries += 1;
            let mark = self.u.mark();
            if self.hyper_sat(st, job.nl[job.todo[d] as usize].0, d as u8 + 2, c, ci) {
                if d + 1 == job.todo.len() {
                    self.stats.res_unified += 1;
                    let mut sats = vec![(job.g, job.i, 1u8)];
                    sats.extend((0..=d).map(|e| {
                        let (c, ci) = job.chosen(e);
                        (c, ci, e as u8 + 2)
                    }));
                    self.emit_hyper(st, job.n, &job.nl, &sats);
                    self.u.undo(mark);
                } else {
                    marks.push(mark);
                    let cands = self.hyper_cands(st, job.nl[job.todo[d + 1] as usize].0);
                    job.frames.push((cands, 0));
                }
            } else {
                self.u.undo(mark);
            }
            if self.empty.is_some() {
                return;
            }
            if self.out_of_time() {
                self.job = Some(job);
                return;
            }
        }
    }

    fn emit_hyper(&mut self, st: &mut Store, n: u32, nl: &[Lit], sats: &[(u32, u32, u8)]) {
        let t0 = Instant::now();
        self.emit_hyper_timed(st, n, nl, sats);
        self.stats.us_emit += t0.elapsed().as_micros() as u64;
    }

    fn emit_hyper_timed(&mut self, st: &mut Store, n: u32, nl: &[Lit], sats: &[(u32, u32, u8)]) {
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut lits = Vec::new();
        for &(x, s) in nl {
            if s {
                lits.push((self.resolve_atom(st, x, 0, &mut names, &mut memo), true));
            }
        }
        for &(c, ci, b) in sats {
            let cl = self.clauses[c as usize].lits.clone();
            for (m, &(x, s)) in cl.iter().enumerate() {
                if m as u32 != ci {
                    lits.push((self.resolve_atom(st, x, b, &mut names, &mut memo), s));
                }
            }
        }
        // satellite k is in bank k + 1
        let mut parents = vec![(n, Img::Bank(0))];
        parents.extend(sats.iter().map(|&(c, _, b)| (c, Img::Bank(b))));
        let subst = self.subst(sats.len() + 1, &names);
        let nvars = names.len() as u32;
        if std::env::var_os("EPIC_RES_DEBUG").is_some() {
            let txt: Vec<String> = lits.iter().map(|&(a, s)| format!("{}{}", if s { "" } else { "~" }, st.show_atom(a))).collect();
            eprintln!("%   hyper nucleus {} sats {:?} => {}", n, sats, txt.join(" | "));
        }
        self.add(st, lits, nvars, From::Infer { parents, subst });
    }

    /// The current substitution, banks `0..n`, for building parent images
    /// later.
    fn subst(&self, n: usize, names: &FxHashMap<(u32, u8), u32>) -> Option<Box<Subst>> {
        Some(Box::new(Subst { banks: self.u.snapshot(n), names: names.iter().map(|(&k, &v)| (k, v)).collect() }))
    }

    fn index_lit(&mut self, st: &Store, c: u32, i: u32, a: AtomId, sign: bool) {
        let slot = self.slots.len() as u32;
        self.slots.push((c, i));
        let pred = st.atoms[a as usize].pred;
        let fp = fingerprint(st, &st.atoms[a as usize].args);
        self.act.entry((pred, sign)).or_insert_with(Index::new).insert(&fp, slot);
    }

    /// Active literals of sign `sign` that may unify with `a`.
    fn partners(&mut self, st: &Store, a: AtomId, sign: bool) -> Vec<(u32, u32)> {
        let pred = st.atoms[a as usize].pred;
        let Some(idx) = self.act.get(&(pred, sign)) else { return Vec::new() };
        self.cand.clear();
        idx.unifiable(&fingerprint(st, &st.atoms[a as usize].args), &mut self.cand);
        self.cand.iter().map(|&s| self.slots[s as usize]).collect()
    }

    fn resolve_atom(
        &self,
        st: &mut Store,
        a: AtomId,
        bank: u8,
        names: &mut FxHashMap<(u32, u8), u32>,
        memo: &mut FxHashMap<(TermId, u8), TermId>,
    ) -> AtomId {
        let pred = st.atoms[a as usize].pred;
        let args = st.atoms[a as usize].args.clone();
        let new: Vec<TermId> = args.iter().map(|&t| self.u.resolve_memo(st, t, bank, names, memo)).collect();
        st.atom(pred, new)
    }

    fn resolve(&mut self, st: &mut Store, a: u32, i: usize, b: u32, j: usize) {
        let (na, nb) = (self.clauses[a as usize].nvars as usize, self.clauses[b as usize].nvars as usize);
        let (xa, xb) = (self.clauses[a as usize].lits[i].0, self.clauses[b as usize].lits[j].0);
        self.u.reset(na, nb);
        self.stats.res_tries += 1;
        let (aargs, bargs) = (st.atoms[xa as usize].args.clone(), st.atoms[xb as usize].args.clone());
        if !aargs.iter().zip(bargs.iter()).all(|(&x, &y)| self.u.unify(st, x, 0, y, 1)) {
            return;
        }
        self.stats.res_unified += 1;
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut lits = Vec::new();
        let (la, lb) = (self.clauses[a as usize].lits.clone(), self.clauses[b as usize].lits.clone());
        for (k, &(x, s)) in la.iter().enumerate() {
            if k != i {
                lits.push((self.resolve_atom(st, x, 0, &mut names, &mut memo), s));
            }
        }
        for (k, &(x, s)) in lb.iter().enumerate() {
            if k != j {
                lits.push((self.resolve_atom(st, x, 1, &mut names, &mut memo), s));
            }
        }
        let subst = self.subst(2, &names);
        let nvars = names.len() as u32;
        self.add(st, lits, nvars, From::Infer { parents: vec![(a, Img::Bank(0)), (b, Img::Bank(1))], subst });
    }

    fn factor(&mut self, st: &mut Store, c: u32, i: usize, j: usize) {
        let n = self.clauses[c as usize].nvars as usize;
        let lits = self.clauses[c as usize].lits.clone();
        self.u.reset(n, 0);
        let (aargs, bargs) = (st.atoms[lits[i].0 as usize].args.clone(), st.atoms[lits[j].0 as usize].args.clone());
        if !aargs.iter().zip(bargs.iter()).all(|(&x, &y)| self.u.unify(st, x, 0, y, 0)) {
            return;
        }
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut out = Vec::new();
        for (k, &(x, s)) in lits.iter().enumerate() {
            if k != j {
                out.push((self.resolve_atom(st, x, 0, &mut names, &mut memo), s));
            }
        }
        let subst = self.subst(1, &names);
        let nvars = names.len() as u32;
        self.add(st, out, nvars, From::Infer { parents: vec![(c, Img::Bank(0))], subst });
    }

    /// The ground instances of input clauses that the refutation uses: for
    /// each, the input formula and the values of its lifted variables.
    /// Variables the refutation leaves open take the value `bot`.
    pub fn instances(&self, st: &mut Store, bot: TermId, limit: usize) -> Option<Vec<(u32, Vec<(u32, TermId)>)>> {
        let root = self.empty?;
        let sigma = vec![bot; self.clauses[root as usize].nvars as usize];
        self.instances_of(st, root, sigma, bot, limit)
    }

    /// Derived clauses of at most `max_lits` literals from clause `from` on:
    /// the lemmas that the model-guided search can use (`search`, `mix`).
    pub fn derived_lemmas(&self, from: usize, max_lits: usize) -> Vec<u32> {
        (from..self.clauses.len())
            .filter(|&c| self.clauses[c].lits.len() <= max_lits && matches!(self.clauses[c].from, From::Infer { .. }))
            .map(|c| c as u32)
            .collect()
    }

    pub fn nclauses(&self) -> usize {
        self.clauses.len()
    }

    /// `mix`: take one given clause in every `n` from the hinted ones.
    pub fn set_hint_every(&mut self, n: u64) {
        self.hint_every = n;
    }

    /// May clause `c` be hinted: a waiting derived clause not hinted yet?
    pub fn hintable(&self, c: u32) -> bool {
        let cl = &self.clauses[c as usize];
        !cl.active && matches!(cl.from, From::Infer { .. }) && !self.hinted.get(c as usize).copied().unwrap_or(false)
    }

    /// `mix`: the SAT model makes waiting clause `c` false; give it sooner.
    pub fn hint(&mut self, c: u32) {
        if self.hinted.len() <= c as usize {
            self.hinted.resize(c as usize + 1, false);
        }
        self.hinted[c as usize] = true;
        self.hint.push(std::cmp::Reverse((self.clauses[c as usize].weight, c)));
        self.stats.hints += 1;
    }

    /// The literals of clause `c`, and its number of variables.
    pub fn lits(&self, c: u32) -> (&[(AtomId, bool)], u32) {
        let cl = &self.clauses[c as usize];
        (&cl.lits, cl.nvars)
    }

    /// The derived clauses of the refutation, each after its parents, the
    /// empty clause last (when it is an input clause, a node with that
    /// clause as its parent).
    pub fn refutation(&self, st: &mut Store) -> Option<Vec<DagNode>> {
        let root = self.empty?;
        if let From::Input { input, vmap } = &self.clauses[root as usize].from {
            // an input clause is empty: the refutation is that clause
            let nvars = self.clauses[root as usize].nvars;
            let img = (0..nvars).map(|v| st.var(v)).collect();
            let parents = vec![(DagParent::Input { input: *input, vmap: vmap.clone() }, img)];
            return Some(vec![DagNode { lits: Vec::new(), nvars, parents }]);
        }
        let mut index: FxHashMap<u32, usize> = FxHashMap::default();
        let mut out: Vec<DagNode> = Vec::new();
        let mut stack = vec![(root, false)];
        while let Some((c, expanded)) = stack.pop() {
            if index.contains_key(&c) {
                continue;
            }
            let From::Infer { parents, subst } = &self.clauses[c as usize].from else { continue };
            if !expanded {
                stack.push((c, true));
                for (p, _) in parents {
                    if matches!(self.clauses[*p as usize].from, From::Infer { .. }) && !index.contains_key(p) {
                        stack.push((*p, false));
                    }
                }
                continue;
            }
            let u = subst.as_ref().map(|s| Unifier::from_snapshot(&s.banks));
            let mut names: FxHashMap<(u32, u8), u32> =
                subst.as_ref().map(|s| s.names.iter().copied().collect()).unwrap_or_default();
            let mut ps = Vec::with_capacity(parents.len());
            for (p, img) in parents {
                let img: Vec<TermId> = match img {
                    Img::Terms(ts) => ts.to_vec(),
                    Img::Bank(b) => {
                        let u = u.as_ref().expect("a bank image needs the substitution");
                        (0..self.clauses[*p as usize].nvars)
                            .map(|v| {
                                let t = st.var(v);
                                u.resolve(st, t, *b, &mut names)
                            })
                            .collect()
                    }
                };
                let src = match &self.clauses[*p as usize].from {
                    From::Input { input, vmap } => DagParent::Input { input: *input, vmap: vmap.clone() },
                    From::Infer { .. } => DagParent::Derived(index[p]),
                };
                ps.push((src, img));
            }
            let cl = &self.clauses[c as usize];
            index.insert(c, out.len());
            out.push(DagNode { lits: cl.lits.to_vec(), nvars: cl.nvars, parents: ps });
        }
        Some(out)
    }

    /// The parents of derived clause `c`, each with the images of its
    /// variables as terms over the variables of `c` (and others, left open).
    fn parent_images(&self, st: &mut Store, c: u32) -> Vec<(u32, Vec<TermId>)> {
        let From::Infer { parents, subst } = &self.clauses[c as usize].from else { return Vec::new() };
        let u = subst.as_ref().map(|s| Unifier::from_snapshot(&s.banks));
        let mut names: FxHashMap<(u32, u8), u32> = subst.as_ref().map(|s| s.names.iter().copied().collect()).unwrap_or_default();
        parents
            .iter()
            .map(|(p, img)| {
                let img: Vec<TermId> = match img {
                    Img::Terms(ts) => ts.to_vec(),
                    Img::Bank(b) => {
                        let u = u.as_ref().expect("a bank image needs the substitution");
                        (0..self.clauses[*p as usize].nvars)
                            .map(|v| {
                                let t = st.var(v);
                                u.resolve(st, t, *b, &mut names)
                            })
                            .collect()
                    }
                };
                (*p, img)
            })
            .collect()
    }

    /// The derived clauses behind derived clause `root`, itself included,
    /// that `known` does not hold, each after its derived parents (`mix`
    /// with lemma terms: those that need epsilon terms of their own).
    pub fn derivation(&self, st: &mut Store, root: u32, known: &dyn Fn(u32) -> bool) -> Vec<LemmaNode> {
        let mut out: Vec<LemmaNode> = Vec::new();
        let mut done: FxHashSet<u32> = FxHashSet::default();
        let mut stack = vec![(root, false)];
        while let Some((c, expanded)) = stack.pop() {
            if done.contains(&c) || known(c) || !matches!(self.clauses[c as usize].from, From::Infer { .. }) {
                continue;
            }
            if !expanded {
                stack.push((c, true));
                if let From::Infer { parents, .. } = &self.clauses[c as usize].from {
                    for (p, _) in parents {
                        stack.push((*p, false));
                    }
                }
                continue;
            }
            let parents = self
                .parent_images(st, c)
                .into_iter()
                .map(|(p, img)| {
                    let src = match &self.clauses[p as usize].from {
                        From::Input { input, vmap } => LemmaParent::Input { input: *input, vmap: vmap.clone() },
                        From::Infer { .. } => LemmaParent::Clause(p),
                    };
                    (src, img)
                })
                .collect();
            let cl = &self.clauses[c as usize];
            done.insert(c);
            out.push(LemmaNode { id: c, lits: cl.lits.to_vec(), parents });
        }
        out
    }

    /// The formula of a clause: the disjunction of its literals, the atoms
    /// of the clausal form's definitions replaced by what they stand for.
    pub fn clause_formula(&self, st: &mut Store, lits: &[Lit]) -> FId {
        let f = clause_form(st, lits);
        expand_defs(st, &self.defs, f, &mut FxHashMap::default())
    }

    /// The input instances from which clause `root`, with its variables
    /// replaced by `sigma`, follows: for each, the input formula and the
    /// values of its lifted variables. Variables left open become `bot`.
    pub fn instances_of(
        &self,
        st: &mut Store,
        root: u32,
        sigma: Vec<TermId>,
        bot: TermId,
        limit: usize,
    ) -> Option<Vec<(u32, Vec<(u32, TermId)>)>> {
        let mut out = Vec::new();
        let mut seen: FxHashSet<(u32, Vec<TermId>)> = FxHashSet::default();
        let mut todo = vec![(root, sigma)];
        while let Some((c, sigma)) = todo.pop() {
            if !seen.insert((c, sigma.clone())) {
                continue;
            }
            if seen.len() > limit {
                return None;
            }
            match &self.clauses[c as usize].from {
                From::Input { input, vmap } => {
                    out.push((*input, vmap.iter().copied().zip(sigma.iter().copied()).collect()));
                }
                From::Infer { parents, subst } => {
                    // the parent images, over the variables of this clause
                    let u = subst.as_ref().map(|s| Unifier::from_snapshot(&s.banks));
                    let mut names: FxHashMap<(u32, u8), u32> =
                        subst.as_ref().map(|s| s.names.iter().copied().collect()).unwrap_or_default();
                    for (p, img) in parents {
                        let img: Vec<TermId> = match img {
                            Img::Terms(ts) => ts.to_vec(),
                            Img::Bank(b) => {
                                let u = u.as_ref().expect("a bank image needs the substitution");
                                (0..self.clauses[*p as usize].nvars)
                                    .map(|v| {
                                        let t = st.var(v);
                                        u.resolve(st, t, *b, &mut names)
                                    })
                                    .collect()
                            }
                        };
                        let env = |v: u32| Some(sigma.get(v as usize).copied().unwrap_or(bot));
                        let mut memo = FxHashMap::default();
                        let s: Vec<TermId> = img.iter().map(|&t| st.subst_term(t, &env, &mut memo)).collect();
                        todo.push((*p, s));
                    }
                }
            }
        }
        Some(out)
    }
}
