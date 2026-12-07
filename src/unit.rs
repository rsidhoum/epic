//! `unit`: epsilon resolution, unit fragment (unit-resulting resolution).
//!
//! The objects are quantifier-free formulas whose terms may contain epsilon
//! terms. A *fact* is a literal `L(y1..yn)`; its variables are shorthand for
//! its own epsilon terms: the fact stands for the closed formula `L(e1..en)`
//! where `e1 = eps y1. ~(! [y2..yn] : L)`, ... are the epsilon terms of
//! `! [y1..yn] : L` (outer variables first), as the translation makes them.
//! `L(e)` gives any instance `L(t)` by one chain of critical formulas.
//!
//! The rules are the input formulas, lifted (their epsilon terms of
//! universal force read as variables, as for resolution), in clausal form by
//! distribution (no definitions, so every clause is a propositional
//! consequence of the formula at the same values). A unit-resulting step
//! takes a rule clause `L1 | .. | Lm` and facts that contradict all of its
//! literals but one, `Lr`, under a most general unifier `s`: the new fact
//! is `Lr s`. When it is made (taken as a given fact), it gets its own
//! epsilon terms `e`, and its justification is the list of (epsilon term,
//! witness) pairs of the critical formulas that instantiate the rule and
//! every premise at `s` with the fact's variables set to `e` (the other
//! variables to `bot`): with those, `Lr(e)` follows propositionally.
//! A refutation is a rule clause whose literals are all contradicted, or
//! two facts that clash; its pairs, with those of every fact it depends on,
//! go to the SAT solver as critical formulas, which refute the input.
//!
//! Unit-resulting resolution is complete for Horn sets (they are unit
//! refutable), not in general. Facts are taken lightest first, with one
//! oldest fact every `ratio` picks; facts heavier than `max_weight` are
//! dropped; a fact that an active fact subsumes is dropped, and an active
//! fact that a new one subsumes is retired.

use crate::clausify::{clause_form, distribute};
use crate::index::fingerprint::{self, Index};
use crate::index::pdtree::PDTree;
use crate::refutation::{Pair, chain, own_terms};
use crate::store::{AtomId, Store, SymId, TermId};
use crate::strategy::{Saturate, Status};
use crate::translate::Lifted;
use crate::under::{
    MAX_SIZE, atom_weight_under, canon_under, ground_under, resolve_atom, tree_size, unify_atoms, vars_of,
};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::time::Instant;

/// The most clauses that the clausal form of one input formula may have.
const MAX_CLAUSES: usize = 256;

struct Rule {
    input: u32,
    /// Literals over the variables `0..nvars`, variable `i` standing for
    /// lifted variable `i` of the input formula.
    lits: Box<[(AtomId, bool)]>,
    nvars: u32,
}

enum Origin {
    /// A unit clause of an input formula: it stands at the input's terms.
    Input,
    /// Rule `rule` at the values `rvals` of its variables, and the
    /// premises at the values of theirs, over the fact's variables
    /// (`0..nvars`) and further ones, which stand for `bot`.
    Derived { rule: u32, rvals: Box<[TermId]>, prem: Box<[(u32, Box<[TermId]>)]> },
}

struct Fact {
    atom: AtomId,
    val: bool,
    nvars: u32,
    origin: Origin,
    /// The epsilon terms it stands at, outer first, each with the variable
    /// it replaces (outer variables free in it), as `chain` takes them.
    own: Box<[(u32, TermId)]>,
    /// `ids[j]`: the variable of `own` that variable `j` of `atom` is.
    ids: Box<[u32]>,
    /// The pairs that justify it at its own terms, once it is made.
    just: Option<Box<[Pair]>>,
    /// The size of its derivation: steps in the tree (inputs 0).
    size: u32,
    active: bool,
    dead: bool,
}

/// A fact derived but not built yet: rule `rule` with every literal but
/// `res` contradicted by a fact. Facts are built when they are picked, so
/// the many that never are cost no terms.
struct Recipe {
    rule: u32,
    res: u32,
    size: u32,
    /// The premises, one per literal but `res` in order, from here in
    /// `Units::rprem`.
    start: u32,
}

#[derive(Default, Debug)]
struct Stats {
    pub rules: usize,
    pub input_facts: usize,
    pub given: usize,
    pub leaves: usize,
    pub generated: usize,
    pub heavy: usize,
    pub kept: usize,
    /// Variants of active facts, dropped.
    pub variants: usize,
    /// Recipes built into facts, when picked.
    pub built: usize,
    pub duplicate: usize,
    pub subsumed: usize,
    pub retired: usize,
    pub lemma_terms: usize,
    /// Facts the refutation depends on, and its pairs.
    pub proof_facts: usize,
    pub proof_pairs: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options {
    /// The heaviest fact kept.
    pub max_weight: u32,
    /// The most distinct variables in a fact kept.
    pub max_vars: u32,
    /// Lightest facts taken per oldest one.
    pub ratio: usize,
    /// Derive negative facts too (not only positive ones).
    pub negative: bool,
    /// Pick by derivation size first, then weight (else by weight).
    pub by_size: bool,
    /// Check new facts for subsumption only when picked (not when derived).
    pub lazy: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options { max_weight: 64, max_vars: u32::MAX, ratio: 4, negative: false, by_size: false, lazy: false }
    }
}

pub struct Units {
    rules: Vec<Rule>,
    gvars: Vec<Vec<(u32, TermId)>>,
    /// Rule literals by predicate and sign: (rule, position).
    by_lit: FxHashMap<(SymId, bool), Vec<(u32, u32)>>,
    facts: Vec<Fact>,
    fact_of: FxHashMap<(AtomId, bool), u32>,
    /// Active facts by predicate and value: for unification, and for the
    /// generalizations of a new fact.
    index: FxHashMap<(SymId, bool), Index>,
    gens: FxHashMap<(SymId, bool), PDTree>,
    /// Recipes waiting, by weight (or size) and by age.
    recipes: Vec<Recipe>,
    rprem: Vec<u32>,
    passive: BinaryHeap<Reverse<(u32, u32)>>,
    fifo: VecDeque<u32>,
    /// Which recipes were taken already (from either queue).
    taken: Vec<bool>,
    /// Hashes of the active facts, up to the names of their variables: a
    /// new variant of one is dropped at once, without the index.
    seen: FxHashSet<u64>,
    /// Structural hashes of ground terms by term (0: not known yet), and
    /// scratch variables, for those.
    ghash: Vec<u64>,
    hvars: Vec<(u32, u8)>,
    picks: usize,
    opts: Options,
    bot: TermId,
    u: Unifier,
    /// Input facts, taken first.
    inputs_left: VecDeque<u32>,
    refuted: Option<Vec<Pair>>,
    stats: Stats,
}

impl Saturate for Units {
    fn saturate(&mut self, st: &mut Store, until: Instant) -> Status {
        if let Some(p) = self.refuted.take() {
            return Status::Refuted(p, Vec::new());
        }
        loop {
            let g = match self.inputs_left.pop_front() {
                Some(f) => f,
                None => match self.pick() {
                    Some(r) => match self.build(st, r) {
                        Some(f) => f,
                        None => continue,
                    },
                    None => return Status::Saturated,
                },
            };
            if self.given(st, g) {
                return Status::Refuted(self.refuted.take().unwrap_or_default(), Vec::new());
            }
            if Instant::now() >= until {
                return Status::Running;
            }
        }
    }

    fn statistics(&self) -> String {
        format!("{:?}", self.stats)
    }
}

impl Units {
    pub fn new(st: &mut Store, lifted: &[Lifted], bot: TermId, opts: Options) -> Self {
        let mut me = Units {
            rules: Vec::new(),
            gvars: Vec::new(),
            by_lit: FxHashMap::default(),
            facts: Vec::new(),
            fact_of: FxHashMap::default(),
            index: FxHashMap::default(),
            gens: FxHashMap::default(),
            recipes: Vec::new(),
            rprem: Vec::new(),
            passive: BinaryHeap::new(),
            fifo: VecDeque::new(),
            taken: Vec::new(),
            seen: FxHashSet::default(),
            ghash: Vec::new(),
            hvars: Vec::new(),
            picks: 0,
            opts,
            bot,
            u: Unifier::default(),
            inputs_left: VecDeque::new(),
            refuted: None,
            stats: Stats::default(),
        };
        for (i, l) in lifted.iter().enumerate() {
            me.gvars.push(l.gvars.clone());
            // the lifted variables, as 0..k
            let map: FxHashMap<u32, TermId> =
                l.gvars.iter().enumerate().map(|(k, &(v, _))| (v, st.var(k as u32))).collect();
            let env = |v: u32| map.get(&v).copied();
            let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
            let Some(clauses) = distribute(st, f, true, MAX_CLAUSES) else { continue };
            for c in clauses {
                if tree_size(st, &c) > MAX_SIZE {
                    continue;
                }
                match c.len() {
                    0 => me.refuted = Some(Vec::new()), // the input is false: the SAT solver sees it
                    1 => me.input_fact(st, i as u32, c[0]),
                    _ => me.add_rule(st, i as u32, c),
                }
            }
        }
        me
    }

    fn add_rule(&mut self, st: &Store, input: u32, lits: Vec<(AtomId, bool)>) {
        let r = self.rules.len() as u32;
        for (p, &(a, s)) in lits.iter().enumerate() {
            self.by_lit.entry((st.atoms[a as usize].pred, s)).or_default().push((r, p as u32));
        }
        let nvars = self.gvars[input as usize].len() as u32;
        self.rules.push(Rule { input, lits: lits.into_boxed_slice(), nvars });
        self.stats.rules += 1;
    }

    /// A unit clause of input `input`: a fact at the input's own terms.
    fn input_fact(&mut self, st: &mut Store, input: u32, (a, s): (AtomId, bool)) {
        // number its variables in order of occurrence
        let mut order: Vec<u32> = Vec::new();
        for &t in st.atoms[a as usize].args.clone().iter() {
            vars_of(st, t, &mut order);
        }
        let map: FxHashMap<u32, TermId> =
            order.iter().enumerate().map(|(j, &v)| (v, st.var(j as u32))).collect();
        let env = |v: u32| map.get(&v).copied();
        let atom = st.subst_atom(a, &env, &mut FxHashMap::default());
        if self.fact_of.contains_key(&(atom, s)) {
            return;
        }
        let gv = &self.gvars[input as usize];
        let ids: Box<[u32]> = order.iter().map(|&v| gv[v as usize].0).collect();
        let id = self.facts.len() as u32;
        self.facts.push(Fact {
            atom,
            val: s,
            nvars: order.len() as u32,
            origin: Origin::Input,
            own: gv.clone().into_boxed_slice(),
            ids,
            just: Some(Box::new([])),
            size: 0,
            active: false,
            dead: false,
        });
        self.fact_of.insert((atom, s), id);
        self.inputs_left.push_back(id);
        self.stats.input_facts += 1;
    }

    /// The recipe of the lightest fact, or every `ratio + 1`-th pick the
    /// oldest.
    fn pick(&mut self) -> Option<u32> {
        self.picks += 1;
        if self.picks.is_multiple_of(self.opts.ratio + 1) {
            while let Some(r) = self.fifo.pop_front() {
                if !std::mem::replace(&mut self.taken[r as usize], true) {
                    return Some(r);
                }
            }
        }
        while let Some(Reverse((_, r))) = self.passive.pop() {
            if !std::mem::replace(&mut self.taken[r as usize], true) {
                return Some(r);
            }
        }
        None
    }

    /// Build the fact of recipe `rc`: `None` if it is a known fact.
    fn build(&mut self, st: &mut Store, rc: u32) -> Option<u32> {
        let Recipe { rule: r, res, size, start } = self.recipes[rc as usize];
        let rule = &self.rules[r as usize];
        let m = rule.lits.len();
        let facts = &self.rprem[start as usize..start as usize + m - 1];
        let mut banks = vec![rule.nvars as usize];
        banks.extend(facts.iter().map(|&f| self.facts[f as usize].nvars as usize));
        self.u.reset_banks(&banks);
        let mut prem: Vec<(u32, u32, u8)> = Vec::with_capacity(m - 1);
        let mut j = 0;
        for (k, &(a, _)) in rule.lits.iter().enumerate() {
            if k == res as usize {
                continue;
            }
            let f = facts[j];
            j += 1;
            let ok = unify_atoms(st, &mut self.u, a, 0, self.facts[f as usize].atom, j as u8);
            debug_assert!(ok, "a recipe's premises unify again");
            if !ok {
                return None;
            }
            prem.push((k as u32, f, j as u8));
        }
        let (a, s) = self.rules[r as usize].lits[res as usize];
        // an instance of an active fact: dropped before it is built, and
        // not counted as a pick (it was not checked when derived)
        if !self.opts.lazy {
            let pred = st.atoms[a as usize].pred;
            let Units { gens, facts, u, .. } = self;
            if let Some(dt) = gens.get_mut(&(pred, s)) {
                let u = &*u;
                let hit = dt.any_generalization_by(
                    st,
                    &st.atoms[a as usize].args,
                    0,
                    &|t, b| u.deref(st, t, b),
                    &mut |f| !facts[f as usize].dead,
                );
                if hit {
                    self.stats.subsumed += 1;
                    self.picks -= 1;
                    return None;
                }
            }
        }
        self.stats.built += 1;
        let mut names = FxHashMap::default();
        let mut memo = FxHashMap::default();
        let atom = resolve_atom(st, &self.u, a, 0, &mut names, &mut memo);
        let n = names.len() as u32;
        if tree_size(st, &[(atom, s)]) > MAX_SIZE {
            return None;
        }
        if self.fact_of.contains_key(&(atom, s)) {
            self.stats.duplicate += 1;
            return None;
        }
        let rn = self.rules[r as usize].nvars;
        let rvals: Box<[TermId]> = (0..rn)
            .map(|i| {
                let v = st.var(i);
                self.u.resolve_memo(st, v, 0, &mut names, &mut memo)
            })
            .collect();
        let pv: Box<[(u32, Box<[TermId]>)]> = prem
            .iter()
            .map(|&(_, f, b)| {
                let vals: Box<[TermId]> = (0..self.facts[f as usize].nvars)
                    .map(|j| {
                        let v = st.var(j);
                        self.u.resolve_memo(st, v, b, &mut names, &mut memo)
                    })
                    .collect();
                (f, vals)
            })
            .collect();
        let id = self.facts.len() as u32;
        self.facts.push(Fact {
            atom,
            val: s,
            nvars: n,
            origin: Origin::Derived { rule: r, rvals, prem: pv },
            own: Box::new([]),
            ids: Box::new([]),
            just: None,
            size,
            active: false,
            dead: false,
        });
        self.fact_of.insert((atom, s), id);
        Some(id)
    }

    /// Take fact `g`: true on a refutation (in `refuted`).
    fn given(&mut self, st: &mut Store, g: u32) -> bool {
        if self.subsumed(st, g) {
            self.facts[g as usize].dead = true;
            self.stats.subsumed += 1;
            return false;
        }
        if self.clash(st, g) {
            return true;
        }
        self.activate(st, g);
        self.stats.given += 1;
        self.hyper(st, g)
    }

    /// Is fact `g` an instance of an active fact?
    fn subsumed(&mut self, st: &Store, g: u32) -> bool {
        let (a, v) = (self.facts[g as usize].atom, self.facts[g as usize].val);
        let pred = st.atoms[a as usize].pred;
        let Some(dt) = self.gens.get_mut(&(pred, v)) else { return false };
        let facts = &self.facts;
        dt.any_generalization(st, &st.atoms[a as usize].args, &mut |f| f != g && !facts[f as usize].dead)
    }

    /// Does fact `g` clash with an active fact? Then the refutation is
    /// recorded.
    fn clash(&mut self, st: &mut Store, g: u32) -> bool {
        let (a, v, n) =
            (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let pred = st.atoms[a as usize].pred;
        let Some(ix) = self.index.get(&(pred, !v)) else { return false };
        let mut cands = Vec::new();
        ix.unifiable(&fingerprint::fingerprint(st, &st.atoms[a as usize].args), &mut cands);
        for h in cands {
            if self.facts[h as usize].dead {
                continue;
            }
            self.u.reset_banks(&[n as usize, self.facts[h as usize].nvars as usize]);
            if unify_atoms(st, &mut self.u, a, 0, self.facts[h as usize].atom, 1) {
                self.make_dag(st, &[g, h]);
                let mut pairs = self.instance_pairs(st, g, 0);
                pairs.extend(self.instance_pairs(st, h, 1));
                pairs.extend(self.dag_pairs(&[g, h]));
                self.stats.proof_pairs = pairs.len();
                self.refuted = Some(pairs);
                return true;
            }
        }
        false
    }

    /// The pairs that take fact `f` from its own terms to its instance
    /// under the unifier (its variables in bank `b`), at `bot` where the
    /// unifier leaves them open.
    fn instance_pairs(&self, st: &mut Store, f: u32, b: u8) -> Vec<Pair> {
        let x = &self.facts[f as usize];
        let mut vals: FxHashMap<u32, TermId> = FxHashMap::default();
        let mut memo = FxHashMap::default();
        for j in 0..x.nvars {
            let v = st.var(j);
            let t = ground_under(st, &self.u, v, b, self.bot, &mut memo);
            vals.insert(x.ids[j as usize], t);
        }
        chain(st, &x.own, &vals)
    }

    /// The pairs of the facts that `roots` depend on, `roots` included.
    fn dag_pairs(&mut self, roots: &[u32]) -> Vec<Pair> {
        let mut seen = FxHashSet::default();
        let mut todo = roots.to_vec();
        let mut out = Vec::new();
        while let Some(f) = todo.pop() {
            if !seen.insert(f) {
                continue;
            }
            let x = &self.facts[f as usize];
            if let Some(j) = &x.just {
                out.extend(j.iter().copied());
            }
            if let Origin::Derived { prem, .. } = &x.origin {
                todo.extend(prem.iter().map(|&(p, _)| p));
            }
        }
        self.stats.proof_facts = seen.len();
        out
    }

    /// Make the facts that `roots` depend on, `roots` included: premises
    /// first (a fact's premises are older, so have smaller numbers). Facts
    /// are made only for a refutation: the search does not need their
    /// epsilon terms.
    fn make_dag(&mut self, st: &mut Store, roots: &[u32]) {
        let mut seen = FxHashSet::default();
        let mut todo = roots.to_vec();
        let mut all = Vec::new();
        while let Some(f) = todo.pop() {
            if !seen.insert(f) {
                continue;
            }
            all.push(f);
            if let Origin::Derived { prem, .. } = &self.facts[f as usize].origin {
                todo.extend(prem.iter().map(|&(p, _)| p));
            }
        }
        all.sort_unstable();
        for f in all {
            self.make(st, f);
        }
    }

    /// Make fact `g`: its own epsilon terms, and the pairs that justify it
    /// there. Its premises must be made.
    fn make(&mut self, st: &mut Store, g: u32) {
        if self.facts[g as usize].just.is_some() {
            return;
        }
        let (atom, val, n) =
            (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let form = clause_form(st, &[(atom, val)]);
        let own = own_terms(st, form, n);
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
        if let Origin::Derived { rule, rvals, prem } = &self.facts[g as usize].origin {
            let r = &self.rules[*rule as usize];
            let gv = &self.gvars[r.input as usize];
            let mut rv: FxHashMap<u32, TermId> = FxHashMap::default();
            for (i, &t) in rvals.iter().enumerate() {
                rv.insert(gv[i].0, st.subst_term(t, &env, &mut memo));
            }
            pairs.extend(chain(st, gv, &rv));
            for (p, pv) in prem.iter() {
                let x = &self.facts[*p as usize];
                let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
                for (j, &t) in pv.iter().enumerate() {
                    m.insert(x.ids[j], st.subst_term(t, &env, &mut memo));
                }
                pairs.extend(chain(st, &x.own, &m));
            }
        }
        let x = &mut self.facts[g as usize];
        x.ids = (0..n).collect();
        x.own = own.into_boxed_slice();
        x.just = Some(pairs.into_boxed_slice());
    }

    fn activate(&mut self, st: &Store, g: u32) {
        let (a, v) = (self.facts[g as usize].atom, self.facts[g as usize].val);
        let pred = st.atoms[a as usize].pred;
        let fp = fingerprint::fingerprint(st, &st.atoms[a as usize].args);
        // retire the active facts that `g` subsumes
        if let Some(dt) = self.gens.get(&(pred, v)) {
            let mut cands = Vec::new();
            dt.instances(st, &st.atoms[a as usize].args, &mut cands);
            for f in cands {
                if !self.facts[f as usize].dead {
                    self.facts[f as usize].dead = true;
                    self.stats.retired += 1;
                }
            }
        }
        self.index.entry((pred, v)).or_insert_with(Index::new).insert(&fp, g);
        if !self.opts.lazy {
            self.u.reset_banks(&[self.facts[g as usize].nvars as usize]);
            let (_, h) = canon_under(st, &self.u, a, v, 0, u32::MAX, &mut self.ghash, &mut self.hvars);
            self.seen.insert(h);
        }
        self.gens.entry((pred, v)).or_insert_with(PDTree::new).insert(st, &st.atoms[a as usize].args, g);
        self.facts[g as usize].active = true;
    }

    /// The unit-resulting steps that use the given fact `g`: true on a
    /// refutation.
    fn hyper(&mut self, st: &mut Store, g: u32) -> bool {
        let (ga, gv, gn) =
            (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let pred = st.atoms[ga as usize].pred;
        let Some(occs) = self.by_lit.get(&(pred, !gv)).cloned() else { return false };
        for (r, o) in occs {
            let rn = self.rules[r as usize].nvars;
            self.u.reset_banks(&[rn as usize, gn as usize]);
            let (ra, _) = self.rules[r as usize].lits[o as usize];
            if !unify_atoms(st, &mut self.u, ra, 0, ga, 1) {
                continue;
            }
            let mut prem = vec![(o, g, 1u8)];
            if self.dfs(st, r, o as usize, g, 0, None, &mut prem, 2) {
                return true;
            }
        }
        false
    }

    /// Positions `k..` of rule `r` (the given fact `g` at `o`): each is
    /// contradicted by an active fact, but one (`res`), the result.
    #[allow(clippy::too_many_arguments)]
    fn dfs(
        &mut self,
        st: &mut Store,
        r: u32,
        o: usize,
        g: u32,
        k: usize,
        res: Option<usize>,
        prem: &mut Vec<(u32, u32, u8)>,
        bank: u8,
    ) -> bool {
        let m = self.rules[r as usize].lits.len();
        if k == m {
            return self.leaf(st, r, res, prem, bank);
        }
        if k == o {
            return self.dfs(st, r, o, g, k + 1, res, prem, bank);
        }
        let (a, s) = self.rules[r as usize].lits[k];
        if res.is_none() && (self.opts.negative || s) && self.dfs(st, r, o, g, k + 1, Some(k), prem, bank) {
            return true;
        }
        let pred = st.atoms[a as usize].pred;
        let cands = {
            let Some(ix) = self.index.get(&(pred, !s)) else { return false };
            let u = &self.u;
            let fp =
                fingerprint::fingerprint_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b));
            let mut c = Vec::new();
            ix.unifiable(&fp, &mut c);
            c
        };
        for f in cands {
            // a combination is made once: with the given fact at its first place
            if self.facts[f as usize].dead || (k < o && f == g) {
                continue;
            }
            let mark = self.u.mark();
            self.u.set_bank(bank, self.facts[f as usize].nvars as usize);
            if unify_atoms(st, &mut self.u, a, 0, self.facts[f as usize].atom, bank) {
                prem.push((k as u32, f, bank));
                let done = self.dfs(st, r, o, g, k + 1, res, prem, bank + 1);
                prem.pop();
                if done {
                    return true;
                }
            }
            self.u.undo(mark);
        }
        false
    }

    /// Every position but `res` contradicted: a new fact, or (no `res`, or
    /// a fact that clashes with the result) a refutation.
    fn leaf(
        &mut self,
        st: &mut Store,
        r: u32,
        res: Option<usize>,
        prem: &[(u32, u32, u8)],
        bank: u8,
    ) -> bool {
        self.stats.leaves += 1;
        let Some(p) = res else {
            self.refute(st, r, prem);
            return true;
        };
        let (a, s) = self.rules[r as usize].lits[p];
        let (w, h) = if self.opts.lazy && self.opts.max_vars == u32::MAX {
            (atom_weight_under(st, &self.u, a, 0, self.opts.max_weight), 0)
        } else {
            canon_under(st, &self.u, a, s, 0, self.opts.max_weight, &mut self.ghash, &mut self.hvars)
        };
        if w > self.opts.max_weight || self.hvars.len() as u32 > self.opts.max_vars {
            self.stats.heavy += 1;
            return false;
        }
        self.stats.generated += 1;
        let pred = st.atoms[a as usize].pred;
        // a variant of an active fact: dropped (an instance of one is
        // dropped when picked, before it is built)
        if !self.opts.lazy && self.seen.contains(&h) {
            self.stats.variants += 1;
            return false;
        }
        // a clash with an active fact: a refutation
        if let Some(ix) = self.index.get(&(pred, !s)) {
            let u = &self.u;
            let fp =
                fingerprint::fingerprint_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b));
            let mut cands = Vec::new();
            ix.unifiable(&fp, &mut cands);
            for h in cands {
                if self.facts[h as usize].dead {
                    continue;
                }
                let mark = self.u.mark();
                self.u.set_bank(bank, self.facts[h as usize].nvars as usize);
                if unify_atoms(st, &mut self.u, a, 0, self.facts[h as usize].atom, bank) {
                    let mut all = prem.to_vec();
                    all.push((p as u32, h, bank));
                    self.refute(st, r, &all);
                    return true;
                }
                self.u.undo(mark);
            }
        }
        // keep its recipe
        let mut ps: Vec<(u32, u32)> = prem.iter().map(|&(k, f, _)| (k, f)).collect();
        ps.sort_unstable();
        let rstart = self.rprem.len() as u32;
        self.rprem.extend(ps.iter().map(|&(_, f)| f));
        let size = 1 + prem.iter().map(|&(_, f, _)| self.facts[f as usize].size).sum::<u32>();
        let id = self.recipes.len() as u32;
        self.recipes.push(Recipe { rule: r, res: p as u32, size, start: rstart });
        self.taken.push(false);
        let key = if self.opts.by_size { size.min(1 << 20) << 10 | w.min(1023) } else { w };
        self.passive.push(Reverse((key, id)));
        self.fifo.push_back(id);
        self.stats.kept += 1;
        false
    }

    /// Rule `r` with every literal contradicted by the premises `prem`
    /// under the unifier: the refutation's pairs.
    fn refute(&mut self, st: &mut Store, r: u32, prem: &[(u32, u32, u8)]) {
        let roots: Vec<u32> = prem.iter().map(|&(_, f, _)| f).collect();
        self.make_dag(st, &roots);
        let rule = &self.rules[r as usize];
        let gv = self.gvars[rule.input as usize].clone();
        let mut memo = FxHashMap::default();
        let mut rv: FxHashMap<u32, TermId> = FxHashMap::default();
        for i in 0..rule.nvars {
            let v = st.var(i);
            rv.insert(gv[i as usize].0, ground_under(st, &self.u, v, 0, self.bot, &mut memo));
        }
        let mut pairs = chain(st, &gv, &rv);
        for &(_, f, b) in prem {
            pairs.extend(self.instance_pairs(st, f, b));
        }
        pairs.extend(self.dag_pairs(&roots));
        self.stats.proof_pairs = pairs.len();
        self.refuted = Some(pairs);
    }
}
