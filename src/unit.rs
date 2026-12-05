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

use crate::pdtree::PDTree;
use crate::index::{self, Index};
use crate::store::{AtomId, FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use crate::translate::Lifted;
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::time::Instant;

/// (epsilon term, witness): the critical formula `A(t) => A(e)`.
pub type Pair = (TermId, TermId);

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
pub struct UnitStats {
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

pub enum UStatus {
    Running,
    /// No fact left to take: nothing more to derive (under the weight bound).
    Saturated,
    /// The pairs of a refutation.
    Refuted(Vec<Pair>),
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
    /// Check new facts for subsumption only when picked (not when derived).
    lazy: bool,
    /// Hashes of the active facts, up to the names of their variables: a
    /// new variant of one is dropped at once, without the index.
    seen: FxHashSet<u64>,
    /// Structural hashes of ground terms by term (0: not known yet), and
    /// scratch variables, for those.
    ghash: Vec<u64>,
    hvars: Vec<(u32, u8)>,
    picks: usize,
    ratio: usize,
    max_weight: u32,
    /// Facts with more distinct variables are dropped.
    max_vars: u32,
    /// Derive negative facts too (not only positive ones).
    negative: bool,
    /// Pick by derivation size first, then weight (else by weight).
    by_size: bool,
    bot: TermId,
    u: Unifier,
    /// Input facts, taken first.
    inputs_left: VecDeque<u32>,
    refuted: Option<Vec<Pair>>,
    pub stats: UnitStats,
}

impl Units {
    pub fn new(
        st: &mut Store,
        lifted: &[Lifted],
        bot: TermId,
        max_weight: u32,
        ratio: usize,
        negative: bool,
        by_size: bool,
        lazy: bool,
        max_vars: u32,
    ) -> Self {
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
            lazy,
            seen: FxHashSet::default(),
            ghash: Vec::new(),
            hvars: Vec::new(),
            picks: 0,
            ratio,
            max_weight,
            max_vars,
            negative,
            by_size,
            bot,
            u: Unifier::default(),
            inputs_left: VecDeque::new(),
            refuted: None,
            stats: UnitStats::default(),
        };
        for (i, l) in lifted.iter().enumerate() {
            me.gvars.push(l.gvars.clone());
            // the lifted variables, as 0..k
            let map: FxHashMap<u32, TermId> =
                l.gvars.iter().enumerate().map(|(k, &(v, _))| (v, st.var(k as u32))).collect();
            let env = |v: u32| map.get(&v).copied();
            let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
            let Some(clauses) = cnf(st, f, true, MAX_CLAUSES) else { continue };
            for c in clauses {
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
        let map: FxHashMap<u32, TermId> = order.iter().enumerate().map(|(j, &v)| (v, st.var(j as u32))).collect();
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

    /// Take facts until `until`, a refutation, or no fact is left.
    pub fn step(&mut self, st: &mut Store, until: Instant) -> UStatus {
        if let Some(p) = self.refuted.take() {
            return UStatus::Refuted(p);
        }
        loop {
            let g = match self.inputs_left.pop_front() {
                Some(f) => f,
                None => match self.pick() {
                    Some(r) => match self.build(st, r) {
                        Some(f) => f,
                        None => continue,
                    },
                    None => return UStatus::Saturated,
                },
            };
            if self.given(st, g) {
                return UStatus::Refuted(self.refuted.take().unwrap_or_default());
            }
            if Instant::now() >= until {
                return UStatus::Running;
            }
        }
    }

    /// The recipe of the lightest fact, or every `ratio + 1`-th pick the
    /// oldest.
    fn pick(&mut self) -> Option<u32> {
        self.picks += 1;
        if self.picks % (self.ratio + 1) == 0 {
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
        if !self.lazy {
            let pred = st.atoms[a as usize].pred;
            let Units { gens, facts, u, .. } = self;
            if let Some(dt) = gens.get_mut(&(pred, s)) {
                let u = &*u;
                let hit = dt.any_generalization_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b), &mut |f| {
                    !facts[f as usize].dead
                });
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
        let (a, v, n) = (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let pred = st.atoms[a as usize].pred;
        let Some(ix) = self.index.get(&(pred, !v)) else { return false };
        let mut cands = Vec::new();
        ix.unifiable(&index::fingerprint(st, &st.atoms[a as usize].args), &mut cands);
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
        crate::search::chain(st, &x.own, &vals)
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
        let (atom, val, n) = (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
        let own = lemma_terms(st, atom, val, n);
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
            pairs.extend(crate::search::chain(st, gv, &rv));
            for (p, pv) in prem.iter() {
                let x = &self.facts[*p as usize];
                let mut m: FxHashMap<u32, TermId> = FxHashMap::default();
                for (j, &t) in pv.iter().enumerate() {
                    m.insert(x.ids[j], st.subst_term(t, &env, &mut memo));
                }
                pairs.extend(crate::search::chain(st, &x.own, &m));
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
        let fp = index::fingerprint(st, &st.atoms[a as usize].args);
        // retire the active facts that `g` subsumes
        if let Some(ix) = self.index.get(&(pred, v)) {
            let mut cands = Vec::new();
            ix.unifiable(&fp, &mut cands);
            let gn = self.facts[g as usize].nvars;
            for f in cands {
                if !self.facts[f as usize].dead && match_atoms(st, a, gn, self.facts[f as usize].atom) {
                    self.facts[f as usize].dead = true;
                    self.stats.retired += 1;
                }
            }
        }
        self.index.entry((pred, v)).or_insert_with(Index::new).insert(&fp, g);
        if !self.lazy {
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
        let (ga, gv, gn) = (self.facts[g as usize].atom, self.facts[g as usize].val, self.facts[g as usize].nvars);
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
        if res.is_none() && (self.negative || s) && self.dfs(st, r, o, g, k + 1, Some(k), prem, bank) {
            return true;
        }
        let pred = st.atoms[a as usize].pred;
        let cands = {
            let Some(ix) = self.index.get(&(pred, !s)) else { return false };
            let u = &self.u;
            let fp = index::fingerprint_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b));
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
    fn leaf(&mut self, st: &mut Store, r: u32, res: Option<usize>, prem: &[(u32, u32, u8)], bank: u8) -> bool {
        self.stats.leaves += 1;
        let Some(p) = res else {
            self.refute(st, r, prem);
            return true;
        };
        let (a, s) = self.rules[r as usize].lits[p];
        let (w, h) = if self.lazy && self.max_vars == u32::MAX {
            (atom_weight_under(st, &self.u, a, 0, self.max_weight), 0)
        } else {
            canon_under(st, &self.u, a, s, 0, self.max_weight, &mut self.ghash, &mut self.hvars)
        };
        if w > self.max_weight || self.hvars.len() as u32 > self.max_vars {
            self.stats.heavy += 1;
            return false;
        }
        self.stats.generated += 1;
        let pred = st.atoms[a as usize].pred;
        // a variant of an active fact: dropped (an instance of one is
        // dropped when picked, before it is built)
        if !self.lazy && self.seen.contains(&h) {
            self.stats.variants += 1;
            return false;
        }
        // a clash with an active fact: a refutation
        if let Some(ix) = self.index.get(&(pred, !s)) {
            let u = &self.u;
            let fp = index::fingerprint_by(st, &st.atoms[a as usize].args, 0, &|t, b| u.deref(st, t, b));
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
        let key = if self.by_size { size.min(1 << 20) << 10 | w.min(1023) } else { w };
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
        let mut pairs = crate::search::chain(st, &gv, &rv);
        for &(_, f, b) in prem {
            pairs.extend(self.instance_pairs(st, f, b));
        }
        pairs.extend(self.dag_pairs(&roots));
        self.stats.proof_pairs = pairs.len();
        self.refuted = Some(pairs);
    }
}

/// The epsilon terms of `! [y0..y(n-1)] : L` (`L` the literal `atom` of
/// value `val`), outer variables first, each with its variable.
fn lemma_terms(st: &mut Store, atom: AtomId, val: bool, n: u32) -> Vec<(u32, TermId)> {
    let a = st.f_atom(atom);
    let mut form = if val { a } else { st.f_not(a) };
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

/// The clauses of `f` (of `~f` if not `pos`) by distribution, literals as
/// (atom, sign), without tautologies; None if there are more than `max`.
pub(crate) fn cnf(st: &Store, f: FId, pos: bool, max: usize) -> Option<Vec<Vec<(AtomId, bool)>>> {
    let concat = |xs: &[FId], p: bool| -> Option<Vec<Vec<(AtomId, bool)>>> {
        let mut out = Vec::new();
        for &x in xs {
            out.extend(cnf(st, x, p, max)?);
            if out.len() > max {
                return None;
            }
        }
        Some(out)
    };
    let product = |xs: &[(FId, bool)]| -> Option<Vec<Vec<(AtomId, bool)>>> {
        let mut acc: Vec<Vec<(AtomId, bool)>> = vec![Vec::new()];
        for &(x, p) in xs {
            let cs = cnf(st, x, p, max)?;
            let mut next = Vec::new();
            for a in &acc {
                for c in &cs {
                    let mut d = a.clone();
                    d.extend(c.iter().copied());
                    d.sort_unstable();
                    d.dedup();
                    if d.windows(2).any(|w| w[0].0 == w[1].0) {
                        continue; // a tautology: an atom with both signs
                    }
                    next.push(d);
                    if next.len() > max {
                        return None;
                    }
                }
            }
            acc = next;
        }
        Some(acc)
    };
    match &st.forms[f as usize] {
        FNode::True => Some(if pos { Vec::new() } else { vec![Vec::new()] }),
        FNode::False => Some(if pos { vec![Vec::new()] } else { Vec::new() }),
        FNode::Atom(a) => Some(vec![vec![(*a, pos)]]),
        FNode::Not(x) => cnf(st, *x, !pos, max),
        FNode::And(xs) => {
            if pos {
                concat(xs, true)
            } else {
                product(&xs.iter().map(|&x| (x, false)).collect::<Vec<_>>())
            }
        }
        FNode::Or(xs) => {
            if pos {
                product(&xs.iter().map(|&x| (x, true)).collect::<Vec<_>>())
            } else {
                concat(xs, false)
            }
        }
        FNode::Imp(a, b) => {
            if pos {
                product(&[(*a, false), (*b, true)])
            } else {
                let mut out = cnf(st, *a, true, max)?;
                out.extend(cnf(st, *b, false, max)?);
                (out.len() <= max).then_some(out)
            }
        }
        FNode::Iff(a, b) => {
            let (x, y) = if pos {
                (product(&[(*a, false), (*b, true)])?, product(&[(*a, true), (*b, false)])?)
            } else {
                (product(&[(*a, true), (*b, true)])?, product(&[(*a, false), (*b, false)])?)
            };
            let mut out = x;
            out.extend(y);
            (out.len() <= max).then_some(out)
        }
    }
}

/// The variables of `t`, in order of first occurrence, added to `out`.
pub(crate) fn vars_of(st: &Store, t: TermId, out: &mut Vec<u32>) {
    if st.terms[t as usize].ground {
        return;
    }
    match &st.terms[t as usize].node {
        TermNode::Var(v) => {
            if !out.contains(v) {
                out.push(*v);
            }
        }
        TermNode::App(_, args) => {
            for &a in args.iter() {
                vars_of(st, a, out);
            }
        }
    }
}

/// The weight of atom `a` (bank `b`) under the unifier: one for the
/// predicate, and the weights of the arguments as the store weighs terms;
/// anything above `limit` may be cut short.
fn atom_weight_under(st: &Store, u: &Unifier, a: AtomId, b: u8, limit: u32) -> u32 {
    let mut w = 1u32;
    for &t in st.atoms[a as usize].args.iter() {
        w = w.saturating_add(term_weight_under(st, u, t, b, limit));
        if w > limit {
            break;
        }
    }
    w
}

fn mix(h: u64, x: u64) -> u64 {
    (h.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95)
}

/// A structural hash of the ground term `t`, never 0 (memoized by term).
fn ground_hash(st: &Store, t: TermId, memo: &mut Vec<u64>) -> u64 {
    if let Some(&h) = memo.get(t as usize) {
        if h != 0 {
            return h;
        }
    }
    let h = match &st.terms[t as usize].node {
        TermNode::Var(v) => mix(2, *v as u64), // cannot happen: `t` is ground
        TermNode::App(f, args) => {
            let mut h = mix(3, *f as u64);
            for &x in args.iter() {
                h = mix(h, ground_hash(st, x, memo));
            }
            h
        }
    } | 1;
    if memo.len() <= t as usize {
        memo.resize(st.terms.len().max(t as usize + 1), 0);
    }
    memo[t as usize] = h;
    h
}

/// The weight of literal `a` of sign `s` (bank `b`) under the unifier, as
/// `atom_weight_under` gives it, and a hash of it up to the names of its
/// variables (numbered in order of occurrence): variants hash alike.
#[allow(clippy::too_many_arguments)]
fn canon_under(
    st: &Store,
    u: &Unifier,
    a: AtomId,
    s: bool,
    b: u8,
    limit: u32,
    memo: &mut Vec<u64>,
    vars: &mut Vec<(u32, u8)>,
) -> (u32, u64) {
    fn term(
        st: &Store,
        u: &Unifier,
        t: TermId,
        b: u8,
        limit: u32,
        memo: &mut Vec<u64>,
        vars: &mut Vec<(u32, u8)>,
    ) -> (u32, u64) {
        let (t, b) = u.deref(st, t, b);
        let info = &st.terms[t as usize];
        if info.ground {
            return (info.weight, ground_hash(st, t, memo));
        }
        match &info.node {
            TermNode::Var(v) => {
                let k = match vars.iter().position(|&x| x == (*v, b)) {
                    Some(k) => k,
                    None => {
                        vars.push((*v, b));
                        vars.len() - 1
                    }
                };
                (1, mix(5, k as u64))
            }
            TermNode::App(f, args) => {
                let eps = matches!(st.syms[*f as usize].kind, SymKind::Eps(_));
                let mut h = mix(3, *f as u64);
                let mut w = if eps { 0u32 } else { 1u32 };
                for &x in args.iter() {
                    let (wx, hx) = term(st, u, x, b, limit, memo, vars);
                    h = mix(h, hx);
                    // as the store weighs an epsilon term: one over its largest argument
                    w = if eps { w.max(wx) } else { w.saturating_add(wx) };
                    if !eps && w > limit {
                        break;
                    }
                }
                (if eps { w + 1 } else { w }, h)
            }
        }
    }
    vars.clear();
    let mut h = mix(7, (st.atoms[a as usize].pred as u64) << 1 | s as u64);
    let mut w = 1u32;
    for &t in st.atoms[a as usize].args.iter() {
        let (wt, ht) = term(st, u, t, b, limit, memo, vars);
        h = mix(h, ht);
        w = w.saturating_add(wt);
        if w > limit {
            break;
        }
    }
    (w, h)
}

fn term_weight_under(st: &Store, u: &Unifier, t: TermId, b: u8, limit: u32) -> u32 {
    let (t, b) = u.deref(st, t, b);
    let info = &st.terms[t as usize];
    if info.ground {
        return info.weight;
    }
    match &info.node {
        TermNode::Var(_) => 1,
        TermNode::App(f, args) => {
            if let SymKind::Eps(_) = st.syms[*f as usize].kind {
                // as the store weighs an epsilon term: one over its largest argument
                1 + args.iter().map(|&x| term_weight_under(st, u, x, b, limit)).max().unwrap_or(0)
            } else {
                let mut w = 1u32;
                for &x in args.iter() {
                    w = w.saturating_add(term_weight_under(st, u, x, b, limit));
                    if w > limit {
                        break;
                    }
                }
                w
            }
        }
    }
}

pub(crate) fn unify_atoms(st: &Store, u: &mut Unifier, a: AtomId, ba: u8, b: AtomId, bb: u8) -> bool {
    let (x, y) = (&st.atoms[a as usize], &st.atoms[b as usize]);
    x.pred == y.pred && x.args.iter().zip(y.args.iter()).all(|(&s, &t)| u.unify(st, s, ba, t, bb))
}

/// Is atom `b` an instance of atom `a` (with `n` variables)? The variables
/// of `b` are constants here.
fn match_atoms(st: &Store, a: AtomId, n: u32, b: AtomId) -> bool {
    let mut bind: Vec<Option<TermId>> = vec![None; n as usize];
    let (x, y) = (&st.atoms[a as usize], &st.atoms[b as usize]);
    x.pred == y.pred && x.args.iter().zip(y.args.iter()).all(|(&p, &t)| match_term(st, p, t, &mut bind))
}

fn match_term(st: &Store, p: TermId, t: TermId, bind: &mut [Option<TermId>]) -> bool {
    if st.terms[p as usize].ground {
        return p == t;
    }
    match &st.terms[p as usize].node {
        TermNode::Var(v) => match bind[*v as usize] {
            Some(x) => x == t,
            None => {
                bind[*v as usize] = Some(t);
                true
            }
        },
        TermNode::App(f, ps) => match &st.terms[t as usize].node {
            TermNode::App(g, ts) if f == g => ps.iter().zip(ts.iter()).all(|(&p, &t)| match_term(st, p, t, bind)),
            _ => false,
        },
    }
}

/// `t` (bank `b`) under the unifier, its open variables at `bot`.
pub(crate) fn ground_under(
    st: &mut Store,
    u: &Unifier,
    t: TermId,
    b: u8,
    bot: TermId,
    memo: &mut FxHashMap<(TermId, u8), TermId>,
) -> TermId {
    let (t, b) = u.deref(st, t, b);
    if st.terms[t as usize].ground {
        return t;
    }
    if let Some(&r) = memo.get(&(t, b)) {
        return r;
    }
    let r = match st.terms[t as usize].node.clone() {
        TermNode::Var(_) => bot,
        TermNode::App(f, args) => {
            let new: Vec<TermId> = args.iter().map(|&x| ground_under(st, u, x, b, bot, memo)).collect();
            st.app(f, new)
        }
    };
    memo.insert((t, b), r);
    r
}

/// Atom `x` (bank `b`) under the unifier, its variables renumbered as in
/// `Unifier::resolve`.
pub(crate) fn resolve_atom(
    st: &mut Store,
    u: &Unifier,
    x: AtomId,
    b: u8,
    names: &mut FxHashMap<(u32, u8), u32>,
    memo: &mut FxHashMap<(TermId, u8), TermId>,
) -> AtomId {
    let pred = st.atoms[x as usize].pred;
    let args = st.atoms[x as usize].args.clone();
    let new: Vec<TermId> = args.iter().map(|&t| u.resolve_memo(st, t, b, names, memo)).collect();
    st.atom(pred, new)
}
