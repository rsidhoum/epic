//! `eres`: epsilon resolution, ordered resolution with selection.
//!
//! The objects are quantifier-free formulas whose terms may contain epsilon
//! terms, as in `unit`, but now clauses rather than literals. A clause
//! `C(y1..yn)` stands for the closed formula `C(e1..en)`, where
//! `e1 = eps y1. ~(! [y2..yn] : C)`, ... are the epsilon terms of
//! `! [y1..yn] : C` (outer variables first), as the translation makes them;
//! `C(e)` gives any instance `C(t)` by one chain of critical formulas.
//!
//! The input clauses are the lifted input formulas in clausal form by
//! distribution (no definitions, so every clause follows propositionally
//! from its formula at the same values); they stand at the input's terms.
//! Binary resolution: from `C | A` and `D | ~B`, with `s` a most general
//! unifier of `A` and `B`, the clause `(C | D)s`. Factoring: from
//! `C | A | B`, the clause `(C | A)s`. When a derived clause is taken as
//! given, it gets its own epsilon terms `e`, and its justification: the
//! (epsilon term, witness) pairs of the critical formulas that instantiate
//! its premises at `s` with its variables set to `e` (the other variables
//! to `bot`); with those, it follows propositionally. The empty clause's
//! pairs, with those of every clause it depends on, go to the SAT solver
//! as critical formulas, which refute the input.
//!
//! Inferences are restricted by selection and an order (`crate::order`): a
//! clause with negative literals resolves only on one of them, the
//! heaviest; a clause without resolves and factors only on its maximal
//! literals. Without selection (`nosel`), every clause resolves and factors
//! on its maximal literals: on Horn rules whose head is the largest
//! literal, that chains backward from the goal. This is complete (ordered resolution with selection), up to
//! the weight bound. Given-clause loop as in `res`: the input clauses
//! first, then in every nine picks the oldest clause once, the lightest
//! negative clause four times, the lightest other clause four times.
//! Forward subsumption against every kept clause; unit deletion by the
//! active unit clauses (a literal whose complement is an instance of one
//! goes, and the unit counts as a premise).

use crate::dtree::DTree;
use crate::index::{fingerprint, Index};
use crate::resolution::{clause_form, clausify_defs_from, expand_defs, match_atom, subsumes, Defs};
use crate::store::{AtomId, FId, Store, SymId, TermId};
use crate::translate::Lifted;
use crate::unify::Unifier;
use crate::unit::{cnf, resolve_atom, unify_atoms, vars_of, Pair};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::time::Instant;

/// A literal: an atom and its sign (`true` is positive).
pub type Lit = (AtomId, bool);

const NONE: u32 = u32::MAX;

/// The most clauses that the clausal form of one input formula may have.
const MAX_CLAUSES: usize = 256;

enum Origin {
    /// A clause of an input formula: it stands at the input's terms.
    Input,
    /// The premises at the values of their variables, over the clause's
    /// variables (`0..nvars`) and further ones, which stand for `bot`.
    Derived { prem: Box<[(u32, Box<[TermId]>)]> },
}

struct Clause {
    lits: Box<[Lit]>,
    nvars: u32,
    weight: u32,
    /// The selected (negative) literal, or `NONE` for a clause without
    /// negative literals.
    sel: u32,
    origin: Origin,
    /// The epsilon terms it stands at, outer first, each with the variable
    /// it replaces (outer variables free in it), as `chain` takes them.
    own: Box<[(u32, TermId)]>,
    /// `ids[j]`: the variable of `own` that variable `j` of the clause is.
    ids: Box<[u32]>,
    /// The pairs that justify it at its own terms, once it is made.
    just: Option<Box<[Pair]>>,
    active: bool,
}

#[derive(Default, Debug)]
pub struct EresStats {
    pub input_clauses: usize,
    pub given: usize,
    pub generated: usize,
    pub tautologies: usize,
    pub heavy: usize,
    pub subsumed: usize,
    /// Literals deleted by unit clauses.
    pub deleted_lits: usize,
    pub kept: usize,
    pub res_tries: usize,
    pub res_unified: usize,
    pub factors: usize,
    pub lemma_terms: usize,
    /// Time (µs) making given clauses (epsilon terms, justification), and
    /// in forward subsumption.
    pub us_make: u64,
    pub us_subsume: u64,
    /// Clauses the refutation depends on, and its pairs.
    pub proof_clauses: usize,
    pub proof_pairs: usize,
}

pub enum EStatus {
    Running,
    /// No clause left to take (under the weight bound).
    Saturated,
    /// The pairs of a refutation.
    Refuted(Vec<Pair>),
}

/// An inference queued by `given`.
#[derive(Clone, Copy)]
enum Task {
    /// Clause, literal, partner, literal.
    Resolve(u32, u32, u32, u32),
    /// Clause, literals: the second goes.
    Factor(u32, u32, u32),
}

pub struct Eres {
    gvars: Vec<Vec<(u32, TermId)>>,
    /// The atoms `$defN(vars)` of inputs too large to put in clausal form by
    /// distribution, named by definitions: what each stands for. A clause
    /// with one stands for the clause with it expanded, so its epsilon terms
    /// and critical formulas never mention it.
    defs: Defs,
    ndefs: usize,
    clauses: Vec<Clause>,
    /// The literals inferences use, of active clauses: the selected ones,
    /// and the maximal ones of clauses without selection. Slots into
    /// `slots`: (clause, literal).
    act: FxHashMap<(SymId, bool), Index>,
    slots: Vec<(u32, u32)>,
    /// Every kept clause by its heaviest literal, for forward subsumption.
    subs: FxHashMap<(SymId, bool), DTree>,
    /// Active unit clauses, for unit deletion.
    units: FxHashMap<(SymId, bool), DTree>,
    inputs_left: VecDeque<u32>,
    fifo: VecDeque<u32>,
    neg: BinaryHeap<Reverse<(u32, u32)>>,
    other: BinaryHeap<Reverse<(u32, u32)>>,
    picks: u64,
    max_weight: u32,
    /// Select a negative literal (else: ordered resolution alone).
    select: bool,
    bot: TermId,
    u: Unifier,
    tasks: VecDeque<Task>,
    refuted: Option<Vec<Pair>>,
    cand: Vec<u32>,
    mbind: Vec<Option<TermId>>,
    mtrail: Vec<u32>,
    mused: Vec<bool>,
    sub_steps: usize,
    pub stats: EresStats,
}

fn lit_weight(st: &Store, a: AtomId) -> u32 {
    st.atoms[a as usize].args.iter().fold(1u32, |w, &t| w.saturating_add(st.terms[t as usize].weight))
}

fn clause_weight(st: &Store, lits: &[Lit]) -> u32 {
    lits.iter().fold(0u32, |w, &(a, _)| w.saturating_add(lit_weight(st, a)))
}

impl Eres {
    pub fn new(st: &mut Store, lifted: &[Lifted], bot: TermId, max_weight: u32, select: bool) -> Self {
        let mut me = Eres {
            gvars: Vec::new(),
            defs: Defs::default(),
            ndefs: 0,
            clauses: Vec::new(),
            act: FxHashMap::default(),
            slots: Vec::new(),
            subs: FxHashMap::default(),
            units: FxHashMap::default(),
            inputs_left: VecDeque::new(),
            fifo: VecDeque::new(),
            neg: BinaryHeap::new(),
            other: BinaryHeap::new(),
            picks: 0,
            max_weight,
            select,
            bot,
            u: Unifier::default(),
            tasks: VecDeque::new(),
            refuted: None,
            cand: Vec::new(),
            mbind: Vec::new(),
            mtrail: Vec::new(),
            mused: Vec::new(),
            sub_steps: 0,
            stats: EresStats::default(),
        };
        for (i, l) in lifted.iter().enumerate() {
            me.gvars.push(l.gvars.clone());
            // the lifted variables, as 0..k
            let map: FxHashMap<u32, TermId> =
                l.gvars.iter().enumerate().map(|(k, &(v, _))| (v, st.var(k as u32))).collect();
            let env = |v: u32| map.get(&v).copied();
            let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
            match cnf(st, f, true, MAX_CLAUSES) {
                Some(clauses) => {
                    for c in clauses {
                        if c.is_empty() {
                            me.refuted = Some(Vec::new()); // the input is false: the SAT solver sees it
                        } else {
                            me.input_clause(st, i as u32, c);
                        }
                    }
                }
                None => {
                    // too many clauses: name subformulas by definitions
                    let (cs, defs, n) = clausify_defs_from(st, std::slice::from_ref(l), me.ndefs);
                    me.ndefs = n;
                    me.defs.extend(defs);
                    for c in cs {
                        if c.lits.is_empty() {
                            me.refuted = Some(Vec::new());
                            continue;
                        }
                        let own = me.gvars[i].clone().into_boxed_slice();
                        let id = me.push(st, c.lits, c.nvars, Origin::Input, own, c.vmap, Some(Box::new([])));
                        me.inputs_left.push_back(id);
                        me.stats.input_clauses += 1;
                    }
                }
            }
        }
        me
    }

    /// A clause of input `input` (literals over its lifted variables
    /// `0..k`): it stands at the input's own terms.
    fn input_clause(&mut self, st: &mut Store, input: u32, lits: Vec<Lit>) {
        // number its variables in order of occurrence
        let mut order: Vec<u32> = Vec::new();
        for &(a, _) in &lits {
            for &t in st.atoms[a as usize].args.clone().iter() {
                vars_of(st, t, &mut order);
            }
        }
        let map: FxHashMap<u32, TermId> = order.iter().enumerate().map(|(j, &v)| (v, st.var(j as u32))).collect();
        let env = |v: u32| map.get(&v).copied();
        let mut memo = FxHashMap::default();
        let lits: Vec<Lit> = lits.iter().map(|&(a, s)| (st.subst_atom(a, &env, &mut memo), s)).collect();
        let gv = &self.gvars[input as usize];
        let ids: Box<[u32]> = order.iter().map(|&v| gv[v as usize].0).collect();
        let own = gv.clone().into_boxed_slice();
        let id = self.push(st, lits, order.len() as u32, Origin::Input, own, ids, Some(Box::new([])));
        self.inputs_left.push_back(id);
        self.stats.input_clauses += 1;
    }

    /// Store a clause, indexed for forward subsumption.
    #[allow(clippy::too_many_arguments)]
    fn push(
        &mut self,
        st: &Store,
        lits: Vec<Lit>,
        nvars: u32,
        origin: Origin,
        own: Box<[(u32, TermId)]>,
        ids: Box<[u32]>,
        just: Option<Box<[Pair]>>,
    ) -> u32 {
        let weight = clause_weight(st, &lits);
        let sel = if !self.select {
            NONE
        } else {
            lits.iter()
                .enumerate()
                .filter(|(_, l)| !l.1)
                .max_by_key(|(_, l)| lit_weight(st, l.0))
                .map_or(NONE, |(i, _)| i as u32)
        };
        let id = self.clauses.len() as u32;
        let key = lits.iter().copied().max_by_key(|&(a, _)| lit_weight(st, a)).unwrap();
        let pred = st.atoms[key.0 as usize].pred;
        self.subs.entry((pred, key.1)).or_insert_with(DTree::new).insert(st, &st.atoms[key.0 as usize].args, id);
        self.clauses.push(Clause {
            lits: lits.into_boxed_slice(),
            nvars,
            weight,
            sel,
            origin,
            own,
            ids,
            just,
            active: false,
        });
        id
    }

    /// Run until `until`, a refutation, or no clause is left.
    pub fn step(&mut self, st: &mut Store, until: Instant) -> EStatus {
        let mut ticks = 0u32;
        loop {
            if let Some(p) = self.refuted.take() {
                return EStatus::Refuted(p);
            }
            ticks = ticks.wrapping_add(1);
            if ticks % 16 == 0 && Instant::now() >= until {
                return EStatus::Running;
            }
            if let Some(t) = self.tasks.pop_front() {
                match t {
                    Task::Resolve(a, i, b, j) => self.resolve(st, a, i as usize, b, j as usize),
                    Task::Factor(c, i, j) => self.factor(st, c, i as usize, j as usize),
                }
                continue;
            }
            let Some(g) = self.pick() else { return EStatus::Saturated };
            self.given(st, g);
        }
    }

    fn pick(&mut self) -> Option<u32> {
        while let Some(c) = self.inputs_left.pop_front() {
            if !self.clauses[c as usize].active {
                return Some(c);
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
            if c.is_some() {
                return c;
            }
        }
        None
    }

    /// Take clause `g`: make it, index the literals it infers on, and
    /// queue its inferences with the active clauses.
    fn given(&mut self, st: &mut Store, g: u32) {
        let t0 = Instant::now();
        self.make(st, g);
        self.stats.us_make += t0.elapsed().as_micros() as u64;
        self.stats.given += 1;
        self.clauses[g as usize].active = true;
        let lits = self.clauses[g as usize].lits.clone();
        if lits.len() == 1 {
            let (a, s) = lits[0];
            let pred = st.atoms[a as usize].pred;
            self.units.entry((pred, s)).or_insert_with(DTree::new).insert(st, &st.atoms[a as usize].args, g);
        }
        let sel = self.clauses[g as usize].sel;
        // the literals it infers on: the selected one, else the maximal ones
        let elig: Vec<usize> = if sel != NONE {
            vec![sel as usize]
        } else {
            (0..lits.len()).filter(|&i| crate::order::maximal(st, &lits, i)).collect()
        };
        if sel == NONE {
            for &i in &elig {
                let (pi, si) = (st.atoms[lits[i].0 as usize].pred, lits[i].1);
                for j in 0..lits.len() {
                    if j == i
                        || lits[j].1 != si
                        || st.atoms[lits[j].0 as usize].pred != pi
                        || (j < i && elig.contains(&j))
                    {
                        continue;
                    }
                    self.tasks.push_back(Task::Factor(g, i as u32, j as u32));
                }
            }
        }
        for &i in &elig {
            let (a, s) = lits[i];
            for (c, j) in self.partners(st, a, !s) {
                self.tasks.push_back(Task::Resolve(g, i as u32, c, j));
            }
        }
        for &i in &elig {
            self.index_lit(st, g, i as u32, lits[i].0, lits[i].1);
        }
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

    fn resolve(&mut self, st: &mut Store, a: u32, i: usize, b: u32, j: usize) {
        self.stats.res_tries += 1;
        let (na, nb) = (self.clauses[a as usize].nvars as usize, self.clauses[b as usize].nvars as usize);
        let (xa, xb) = (self.clauses[a as usize].lits[i].0, self.clauses[b as usize].lits[j].0);
        self.u.reset(na, nb);
        if !unify_atoms(st, &mut self.u, xa, 0, xb, 1) {
            return;
        }
        self.stats.res_unified += 1;
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut lits = Vec::new();
        let (la, lb) = (self.clauses[a as usize].lits.clone(), self.clauses[b as usize].lits.clone());
        for (k, &(x, s)) in la.iter().enumerate() {
            if k != i {
                lits.push((resolve_atom(st, &self.u, x, 0, &mut names, &mut memo), s));
            }
        }
        for (k, &(x, s)) in lb.iter().enumerate() {
            if k != j {
                lits.push((resolve_atom(st, &self.u, x, 1, &mut names, &mut memo), s));
            }
        }
        self.add(st, lits, names, memo, &[(a, 0), (b, 1)]);
    }

    fn factor(&mut self, st: &mut Store, c: u32, i: usize, j: usize) {
        let n = self.clauses[c as usize].nvars as usize;
        let lits = self.clauses[c as usize].lits.clone();
        if lits[i].1 != lits[j].1 {
            return;
        }
        self.u.reset(n, 0);
        if !unify_atoms(st, &mut self.u, lits[i].0, 0, lits[j].0, 0) {
            return;
        }
        self.stats.factors += 1;
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let mut out = Vec::new();
        for (k, &(x, s)) in lits.iter().enumerate() {
            if k != j {
                out.push((resolve_atom(st, &self.u, x, 0, &mut names, &mut memo), s));
            }
        }
        self.add(st, out, names, memo, &[(c, 0)]);
    }

    /// A derived clause, its literals under the unifier (variables named
    /// in `names`), from the premises (clause, bank).
    fn add(
        &mut self,
        st: &mut Store,
        mut lits: Vec<Lit>,
        mut names: FxHashMap<(u32, u8), u32>,
        mut memo: FxHashMap<(TermId, u8), TermId>,
        prem: &[(u32, u8)],
    ) {
        self.stats.generated += 1;
        // duplicates and tautologies
        let mut i = 0;
        while i < lits.len() {
            if lits[..i].contains(&lits[i]) {
                lits.remove(i);
                continue;
            }
            if lits[..i].contains(&(lits[i].0, !lits[i].1)) {
                self.stats.tautologies += 1;
                return;
            }
            i += 1;
        }
        let n0 = names.len() as u32;
        // the premises at the values of their variables, over the names of
        // the clause's variables (and further ones, which stand for `bot`)
        let mut pv: Vec<(u32, Box<[TermId]>)> = prem
            .iter()
            .map(|&(p, b)| {
                let vals: Box<[TermId]> = (0..self.clauses[p as usize].nvars)
                    .map(|j| {
                        let v = st.var(j);
                        self.u.resolve_memo(st, v, b, &mut names, &mut memo)
                    })
                    .collect();
                (p, vals)
            })
            .collect();
        // unit deletion: a literal whose complement is an instance of an
        // active unit clause goes, and the unit is a premise
        let mut deleted = false;
        let mut k = 0;
        while k < lits.len() {
            let (a, s) = lits[k];
            match self.unit_match(st, a, !s) {
                Some(m) => {
                    lits.remove(k);
                    pv.push(m);
                    deleted = true;
                    self.stats.deleted_lits += 1;
                }
                None => k += 1,
            }
        }
        let n = if deleted {
            // renumber: the variables left in order, the others for `bot`
            let mut order: Vec<u32> = Vec::new();
            for &(a, _) in &lits {
                for &t in st.atoms[a as usize].args.clone().iter() {
                    vars_of(st, t, &mut order);
                }
            }
            let n = order.len() as u32;
            let rho: FxHashMap<u32, TermId> = order.iter().enumerate().map(|(i, &v)| (v, st.var(i as u32))).collect();
            let extra = st.var(n);
            let env = |v: u32| Some(rho.get(&v).copied().unwrap_or(extra));
            let mut m = FxHashMap::default();
            for l in lits.iter_mut() {
                l.0 = st.subst_atom(l.0, &env, &mut m);
            }
            for (_, vals) in pv.iter_mut() {
                for t in vals.iter_mut() {
                    *t = st.subst_term(*t, &env, &mut m);
                }
            }
            n
        } else {
            n0
        };
        if lits.is_empty() {
            self.refute(st, &pv);
            return;
        }
        let weight = clause_weight(st, &lits);
        if weight > self.max_weight {
            self.stats.heavy += 1;
            return;
        }
        // forward subsumption
        let t0 = Instant::now();
        for &(a, s) in &lits {
            let pred = st.atoms[a as usize].pred;
            let Some(idx) = self.subs.get_mut(&(pred, s)) else { continue };
            self.cand.clear();
            idx.generalizations(st, &st.atoms[a as usize].args, &mut self.cand);
            for &d in &self.cand {
                let dc = &self.clauses[d as usize];
                if dc.weight > weight || dc.lits.len() > lits.len() {
                    continue;
                }
                if subsumes(st, &dc.lits, dc.nvars, &lits, &mut self.mbind, &mut self.mtrail, &mut self.mused, &mut self.sub_steps) {
                    self.stats.subsumed += 1;
                    self.stats.us_subsume += t0.elapsed().as_micros() as u64;
                    return;
                }
            }
        }
        self.stats.us_subsume += t0.elapsed().as_micros() as u64;
        let negative = lits.iter().all(|l| !l.1);
        let id = self.push(st, lits, n, Origin::Derived { prem: pv.into_boxed_slice() }, Box::new([]), Box::new([]), None);
        let w = self.clauses[id as usize].weight;
        self.fifo.push_back(id);
        if negative {
            self.neg.push(Reverse((w, id)));
        } else {
            self.other.push(Reverse((w, id)));
        }
        self.stats.kept += 1;
    }

    /// An active unit clause of sign `s` whose atom generalizes `a`, and
    /// the values of its variables.
    fn unit_match(&mut self, st: &Store, a: AtomId, s: bool) -> Option<(u32, Box<[TermId]>)> {
        let pred = st.atoms[a as usize].pred;
        let dt = self.units.get_mut(&(pred, s))?;
        self.cand.clear();
        dt.generalizations(st, &st.atoms[a as usize].args, &mut self.cand);
        for &uc in &self.cand {
            let x = &self.clauses[uc as usize];
            self.mbind.clear();
            self.mbind.resize(x.nvars as usize, None);
            self.mtrail.clear();
            if match_atom(st, x.lits[0].0, a, &mut self.mbind, &mut self.mtrail) {
                let bot = self.bot;
                return Some((uc, self.mbind.iter().map(|b| b.unwrap_or(bot)).collect()));
            }
        }
        None
    }

    /// The empty clause from the premises at their values (variables
    /// standing for `bot`): the refutation's pairs.
    fn refute(&mut self, st: &mut Store, pv: &[(u32, Box<[TermId]>)]) {
        let bot = self.bot;
        let env = |_: u32| Some(bot);
        let mut memo = FxHashMap::default();
        let mut pairs = Vec::new();
        for (p, vals) in pv {
            let x = &self.clauses[*p as usize];
            let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
            for (j, &t) in vals.iter().enumerate() {
                m.insert(x.ids[j], st.subst_term(t, &env, &mut memo));
            }
            pairs.extend(crate::search::chain(st, &x.own, &m));
        }
        let roots: Vec<u32> = pv.iter().map(|&(p, _)| p).collect();
        pairs.extend(self.dag_pairs(&roots));
        self.stats.proof_pairs = pairs.len();
        self.refuted = Some(pairs);
    }

    /// The pairs of the clauses that `roots` depend on, `roots` included.
    fn dag_pairs(&mut self, roots: &[u32]) -> Vec<Pair> {
        let mut seen = FxHashSet::default();
        let mut todo = roots.to_vec();
        let mut out = Vec::new();
        while let Some(c) = todo.pop() {
            if !seen.insert(c) {
                continue;
            }
            let x = &self.clauses[c as usize];
            if let Some(j) = &x.just {
                out.extend(j.iter().copied());
            }
            if let Origin::Derived { prem } = &x.origin {
                todo.extend(prem.iter().map(|&(p, _)| p));
            }
        }
        self.stats.proof_clauses = seen.len();
        out
    }

    /// Make clause `g`: its own epsilon terms, and the pairs that justify
    /// it there.
    fn make(&mut self, st: &mut Store, g: u32) {
        if self.clauses[g as usize].just.is_some() {
            return;
        }
        let n = self.clauses[g as usize].nvars;
        let mut form = clause_form(st, &self.clauses[g as usize].lits);
        if !self.defs.is_empty() {
            form = expand_defs(st, &self.defs, form, &mut FxHashMap::default());
        }
        let own = lemma_terms(st, form, n);
        self.stats.lemma_terms += own.len();
        // the closed values of its variables
        let mut vals: Vec<TermId> = Vec::with_capacity(n as usize);
        for &(_, e) in &own {
            let t = {
                let env = |w: u32| vals.get(w as usize).copied();
                st.subst_term(e, &env, &mut FxHashMap::default())
            };
            vals.push(t);
        }
        let bot = self.bot;
        let env = |w: u32| Some(vals.get(w as usize).copied().unwrap_or(bot));
        let mut memo = FxHashMap::default();
        let mut pairs = Vec::new();
        if let Origin::Derived { prem } = &self.clauses[g as usize].origin {
            for (p, pv) in prem.iter() {
                let x = &self.clauses[*p as usize];
                let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
                for (j, &t) in pv.iter().enumerate() {
                    m.insert(x.ids[j], st.subst_term(t, &env, &mut memo));
                }
                pairs.extend(crate::search::chain(st, &x.own, &m));
            }
        }
        let x = &mut self.clauses[g as usize];
        x.ids = (0..n).collect();
        x.own = own.into_boxed_slice();
        x.just = Some(pairs.into_boxed_slice());
    }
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

/// The epsilon terms of `! [y0..y(n-1)] : form`, outer variables first,
/// each with its variable.
fn lemma_terms(st: &mut Store, mut form: FId, n: u32) -> Vec<(u32, TermId)> {
    let mut gv = Vec::with_capacity(n as usize);
    for x in (0..n).rev() {
        let neg = st.f_not(form);
        let e = st.epsilon(x, neg, true);
        form = st.subst1(form, x, e);
        gv.push((x, e));
    }
    gv.reverse();
    gv
}
