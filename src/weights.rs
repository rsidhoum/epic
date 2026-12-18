//! The weight `w` by which the queues of `eres` and `unit` order clauses,
//! with parameters, and what clauses have of the goal.
//!
//! By default it is the number of symbols, where an epsilon term counts one
//! more than its largest argument, as the store weighs terms. The
//! parameters weigh function and predicate symbols, variables and epsilon
//! symbols apart, and multiply the weight of positive literals and of the
//! heaviest literal of a clause (by tenths), as E's weight functions do.
//! Relative to the goal (the clauses of the negated conjecture), the
//! symbols that no goal clause has may weigh more (E's conjecture relative
//! weights), and so may the clauses that do not descend from the goal
//! (Vampire's non-goal weight coefficient). On a problem without goal
//! those two do nothing. All this changes the order of the queues only:
//! the limits on the weight of what is kept stay on the number of symbols.

use crate::clausify::Lit;
use crate::store::{Store, SymId, SymKind, TermId, TermNode};
use crate::under::{first_step, walk_above};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};

/// The parameters of `w`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Weights {
    /// A function or predicate symbol.
    pub fw: u32,
    /// A variable.
    pub vw: u32,
    /// An epsilon symbol; 0: as `fw`.
    pub ew: u32,
    /// A positive literal weighs `pm` tenths of its weight.
    pub pm: u32,
    /// The heaviest literal of a clause weighs `ml` tenths of its weight.
    pub ml: u32,
    /// A symbol that no goal clause has weighs `cm` tenths of its weight.
    pub cm: u32,
    /// A clause that does not descend from the goal weighs `nwc` tenths of
    /// its weight.
    pub nwc: u32,
}

impl Default for Weights {
    fn default() -> Self {
        Weights { fw: 1, vw: 1, ew: 0, pm: 10, ml: 10, cm: 10, nwc: 10 }
    }
}

impl Weights {
    /// Reads a setting `fwN`, `vwN`, `ewN`, `pmN`, `mlN`, `cmN` or `nwcN`
    /// (split by `strategy::setting`); false if it is none of them.
    pub fn set(&mut self, name: &str, n: u32) -> bool {
        match name {
            "fw" => self.fw = n,
            "vw" => self.vw = n,
            "ew" => self.ew = n,
            "pm" => self.pm = n,
            "ml" => self.ml = n,
            "cm" => self.cm = n,
            "nwc" => self.nwc = n,
            _ => return false,
        }
        true
    }

    /// The settings that `set` reads to make them, the default ones left
    /// out.
    pub fn settings(&self) -> Vec<String> {
        let d = Weights::default();
        let all = [
            ("fw", self.fw, d.fw),
            ("vw", self.vw, d.vw),
            ("ew", self.ew, d.ew),
            ("pm", self.pm, d.pm),
            ("ml", self.ml, d.ml),
            ("cm", self.cm, d.cm),
            ("nwc", self.nwc, d.nwc),
        ];
        all.iter().filter(|&&(_, n, default)| n != default).map(|(name, n, _)| format!("{name}{n}")).collect()
    }

    /// Do they give the number of symbols?
    fn neutral(&self) -> bool {
        Weights { ew: 0, ..*self } == Weights::default() && self.ew <= 1
    }
}

/// The symbols that occur in the clauses `goal`, by symbol; `None` if
/// there is no such clause.
pub fn goal_symbols<'a>(st: &Store, goal: impl IntoIterator<Item = &'a [Lit]>) -> Option<Vec<bool>> {
    fn term(st: &Store, t: TermId, seen: &mut FxHashSet<TermId>, out: &mut Vec<bool>) {
        if let TermNode::App(f, args) = &st.terms[t as usize].node
            && seen.insert(t)
        {
            out[*f as usize] = true;
            args.iter().for_each(|&x| term(st, x, seen, out));
        }
    }
    let mut out = vec![false; st.syms.len()];
    let mut seen = FxHashSet::default();
    let mut any = false;
    for &(a, _) in goal.into_iter().flatten() {
        out[st.atoms[a as usize].pred as usize] = true;
        st.atoms[a as usize].args.iter().for_each(|&t| term(st, t, &mut seen, &mut out));
        any = true;
    }
    any.then_some(out)
}

/// In `Weigher::memo`, a weight kept in `Weigher::heavy`.
const HEAVY: u32 = u32::MAX - 1;

/// The weights of terms, and their symbols foreign to the goal,
/// remembered: terms never change.
pub struct Weigher {
    w: Weights,
    neutral: bool,
    /// By symbol, does a goal clause have it? `None` without a goal; a
    /// symbol made after the input has none.
    goal: Option<Vec<bool>>,
    /// The weight of each term without a unifier, in tenths, and its
    /// occurrences of foreign symbols; `u32::MAX` if not known, `HEAVY` if
    /// the weight is in `heavy`.
    memo: Vec<(u32, u32)>,
    /// The weights of `HEAVY` tenths or more, which `memo` cannot hold: a
    /// weight met again is the one first computed, whatever its size, so
    /// that a term weighs the same whatever was weighed before it.
    heavy: FxHashMap<TermId, u64>,
    /// The steps of the walk of a literal under a unifier (`lit_walk`).
    steps: u32,
}

impl Weigher {
    /// With `goal`, the symbols of the goal clauses (`goal_symbols`).
    pub fn new(mut w: Weights, goal: Option<Vec<bool>>) -> Self {
        if goal.is_none() {
            (w.cm, w.nwc) = (10, 10);
        }
        Weigher { w, neutral: w.neutral(), goal, memo: Vec::new(), heavy: FxHashMap::default(), steps: 0 }
    }

    /// The weight of a clause, which descends from the goal or not; `sym`,
    /// its number of symbols, when the parameters are the default ones.
    pub fn clause(&mut self, st: &Store, lits: &[Lit], goal: bool, sym: u32) -> u32 {
        if self.neutral {
            return sym;
        }
        let lits: Vec<u64> = lits.iter().map(|&l| self.lit(st, l, None).0).collect();
        self.total(&lits, goal)
    }

    /// The weight of literal `l` at bank `b` under the unifier, as
    /// `under::canon_under` weighs it, as for `clause`.
    pub fn lit_under(&mut self, st: &Store, u: &Unifier, l: Lit, b: u8, goal: bool, sym: u32) -> u32 {
        if self.neutral {
            return sym;
        }
        let w = self.lit_walk(st, u, l, b).0;
        self.total(&[w], goal)
    }

    /// The occurrences of symbols foreign to the goal in a clause, where an
    /// epsilon term counts those of its largest argument, as for the
    /// weight.
    pub fn far(&mut self, st: &Store, lits: &[Lit]) -> u32 {
        lits.iter().fold(0, |n, &l| n.saturating_add(self.lit(st, l, None).1))
    }

    /// The same for literal `l` at bank `b` under the unifier.
    pub fn far_under(&mut self, st: &Store, u: &Unifier, l: Lit, b: u8) -> u32 {
        self.lit_walk(st, u, l, b).1
    }

    /// `lit` under the unifier: walked as a tree, unless that takes more
    /// than `LARGE` steps (`EPS_WALK` with epsilon terms of the problem's
    /// own, `under::first_step`); then walked again by `lit_shared`, which
    /// gives the same.
    fn lit_walk(&mut self, st: &Store, u: &Unifier, l: Lit, b: u8) -> (u64, u32) {
        self.steps = first_step(st);
        let r = self.lit(st, l, Some((u, b)));
        if self.steps > walk_above() {
            return self.lit_shared(st, u, l, b);
        }
        r
    }

    /// A clause from the weights of its literals, in hundredths: their sum,
    /// the heaviest counted `ml` tenths, times `nwc` tenths if it does not
    /// descend from the goal, rounded.
    fn total(&self, lits: &[u64], goal: bool) -> u32 {
        let sum = lits.iter().fold(0u64, |s, &w| s.saturating_add(w));
        let max = lits.iter().copied().max().unwrap_or(0);
        let mut w = (sum - max).saturating_add(max.saturating_mul(self.w.ml as u64) / 10);
        if !goal {
            w = w.saturating_mul(self.w.nwc as u64) / 10;
        }
        (w.saturating_add(50) / 100).min(u32::MAX as u64) as u32
    }

    fn foreign(&self, s: SymId) -> bool {
        self.goal.as_ref().is_some_and(|g| !g.get(s as usize).copied().unwrap_or(false))
    }

    /// Symbol `s` of weight `base`, in tenths.
    fn symbol(&self, s: SymId, base: u32) -> u64 {
        base as u64 * if self.foreign(s) { self.w.cm } else { 10 } as u64
    }

    /// A literal: its weight in hundredths, and its foreign symbols.
    fn lit(&mut self, st: &Store, (a, s): Lit, under: Option<(&Unifier, u8)>) -> (u64, u32) {
        let pred = st.atoms[a as usize].pred;
        let (mut w, mut far) = (self.symbol(pred, self.w.fw), self.foreign(pred) as u32);
        for &t in st.atoms[a as usize].args.iter() {
            let (wt, ft) = self.term(st, t, under);
            (w, far) = (w.saturating_add(wt), far.saturating_add(ft));
        }
        (w.saturating_mul(if s { self.w.pm } else { 10 } as u64), far)
    }

    /// A term, under the unifier if there is one: its weight in tenths,
    /// and its foreign symbols.
    fn term(&mut self, st: &Store, t: TermId, under: Option<(&Unifier, u8)>) -> (u64, u32) {
        let (t, under) = match under {
            Some((u, b)) => {
                // past `LARGE` steps, the walk is given up (`lit_walk`)
                self.steps += 1;
                if self.steps > walk_above() {
                    return (0, 0);
                }
                let (t, b) = u.deref(st, t, b);
                // a term with variables weighs what they are bound to
                (t, (!st.terms[t as usize].ground).then_some((u, b)))
            }
            None => (t, None),
        };
        let known = under.is_none();
        if known && let Some(&(w, far)) = self.memo.get(t as usize).filter(|m| m.0 != u32::MAX) {
            return (if w == HEAVY { self.heavy[&t] } else { w as u64 }, far);
        }
        let (w, far) = match &st.terms[t as usize].node {
            TermNode::Var(_) => (self.w.vw as u64 * 10, 0),
            TermNode::App(f, args) => {
                let own = self.foreign(*f) as u32;
                if let SymKind::Eps(_) = st.syms[*f as usize].kind {
                    let ew = if self.w.ew == 0 { self.w.fw } else { self.w.ew };
                    let (mut w, mut far) = (0, 0);
                    for &x in args.iter() {
                        let (wx, fx) = self.term(st, x, under);
                        (w, far) = (w.max(wx), far.max(fx));
                    }
                    (w.saturating_add(self.symbol(*f, ew)), far.saturating_add(own))
                } else {
                    let (mut w, mut far) = (self.symbol(*f, self.w.fw), own);
                    for &x in args.iter() {
                        let (wx, fx) = self.term(st, x, under);
                        (w, far) = (w.saturating_add(wx), far.saturating_add(fx));
                    }
                    (w, far)
                }
            }
        };
        if known {
            if self.memo.len() <= t as usize {
                self.memo.resize(st.terms.len().max(t as usize + 1), (u32::MAX, 0));
            }
            if w >= HEAVY as u64 {
                self.heavy.insert(t, w);
            }
            self.memo[t as usize] = (w.min(HEAVY as u64) as u32, far);
        }
        (w, far)
    }

    /// `lit` under the unifier, walking each (term, bank) once: the
    /// instance of a literal may be a small dag but a huge tree. Under
    /// fixed bindings, the weight of a term and its foreign symbols depend
    /// on nothing else, so those of a subterm met again are kept.
    #[cold]
    #[inline(never)]
    fn lit_shared(&mut self, st: &Store, u: &Unifier, (a, s): Lit, b: u8) -> (u64, u32) {
        let mut done = FxHashMap::default();
        let pred = st.atoms[a as usize].pred;
        let (mut w, mut far) = (self.symbol(pred, self.w.fw), self.foreign(pred) as u32);
        for &t in st.atoms[a as usize].args.iter() {
            let (wt, ft) = self.term_shared(st, u, t, b, &mut done);
            (w, far) = (w.saturating_add(wt), far.saturating_add(ft));
        }
        (w.saturating_mul(if s { self.w.pm } else { 10 } as u64), far)
    }

    /// `term` under the unifier for `lit_shared`: `done` holds the weights
    /// and foreign symbols of the (term, bank) pairs met so far.
    fn term_shared(
        &mut self,
        st: &Store,
        u: &Unifier,
        t: TermId,
        b: u8,
        done: &mut FxHashMap<(TermId, u8), (u64, u32)>,
    ) -> (u64, u32) {
        let (t, b) = u.deref(st, t, b);
        if st.is_ground(t) {
            return self.term(st, t, None);
        }
        if let Some(&r) = done.get(&(t, b)) {
            return r;
        }
        let r = match &st.terms[t as usize].node {
            TermNode::Var(_) => (self.w.vw as u64 * 10, 0),
            TermNode::App(f, args) => {
                let own = self.foreign(*f) as u32;
                if let SymKind::Eps(_) = st.syms[*f as usize].kind {
                    let ew = if self.w.ew == 0 { self.w.fw } else { self.w.ew };
                    let (mut w, mut far) = (0, 0);
                    for &x in args.iter() {
                        let (wx, fx) = self.term_shared(st, u, x, b, done);
                        (w, far) = (w.max(wx), far.max(fx));
                    }
                    (w.saturating_add(self.symbol(*f, ew)), far.saturating_add(own))
                } else {
                    let (mut w, mut far) = (self.symbol(*f, self.w.fw), own);
                    for &x in args.iter() {
                        let (wx, fx) = self.term_shared(st, u, x, b, done);
                        (w, far) = (w.saturating_add(wx), far.saturating_add(fx));
                    }
                    (w, far)
                }
            }
        };
        done.insert((t, b), r);
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::AtomId;
    use crate::under::LARGE;
    use crate::under::tests::WALK_ABOVE;

    /// `p(f(X, a), eps x. q(x, X))` and `~ q(a, Y)`.
    fn clause(st: &mut Store) -> Vec<Lit> {
        let (p, q) = (st.sym("p", 2, true), st.sym("q", 2, true));
        let (f, a) = (st.sym("f", 2, false), st.sym("a", 0, false));
        let (x, y, z) = (st.var(0), st.var(1), st.var(100));
        let a = st.app(a, vec![]);
        let fxa = st.app(f, vec![x, a]);
        let qzx = st.atom(q, vec![z, x]);
        let body = st.f_atom(qzx);
        let e = st.epsilon(100, body, true);
        vec![(st.atom(p, vec![fxa, e]), true), (st.atom(q, vec![a, y]), false)]
    }

    fn sym(st: &Store, lits: &[Lit]) -> u32 {
        let lit =
            |a: AtomId| st.atoms[a as usize].args.iter().map(|&t| st.terms[t as usize].weight).sum::<u32>();
        lits.iter().map(|&(a, _)| 1 + lit(a)).sum()
    }

    #[test]
    fn the_default_weight_is_the_number_of_symbols() {
        let mut st = Store::new();
        let lits = clause(&mut st);
        // p, f, X, a, and the epsilon term over X; q, a, Y
        assert_eq!(sym(&st, &lits), 9);
        let mut w = Weigher::new(Weights::default(), None);
        assert!(w.neutral);
        assert_eq!(w.clause(&st, &lits, false, 9), 9);
        // the same without the shortcut
        w.neutral = false;
        assert_eq!(w.clause(&st, &lits, false, 0), 9);
        assert_eq!(w.clause(&st, &lits[..1], true, 0), 6);
        assert!(Weigher::new(Weights { ew: 1, ..Weights::default() }, None).neutral);
        // relative to a goal that does not exist
        assert!(Weigher::new(Weights { cm: 20, nwc: 30, ..Weights::default() }, None).neutral);
    }

    #[test]
    fn parameters_weigh_symbols_and_literals() {
        let mut st = Store::new();
        let lits = clause(&mut st);
        let w = |ws: Weights| Weigher::new(ws, None).clause(&st, &lits, false, 9);
        let d = Weights::default();
        // six symbols (p f a eps q a) and three variables (X X Y)
        assert_eq!(w(Weights { fw: 2, ..d }), 15);
        assert_eq!(w(Weights { vw: 0, ..d }), 6);
        assert_eq!(w(Weights { ew: 3, ..d }), 11);
        // p(..) weighs 6, ~q(a, Y) 3
        assert_eq!(w(Weights { pm: 15, ..d }), 12);
        assert_eq!(w(Weights { ml: 20, ..d }), 15);
        assert_eq!(w(Weights { pm: 5, ml: 20, ..d }), 9);
    }

    #[test]
    fn a_literal_under_a_unifier_weighs_its_instance() {
        let mut st = Store::new();
        let lits = clause(&mut st);
        let (g, b) = (st.sym("g", 1, false), st.sym("b", 0, false));
        let b = st.app(b, vec![]);
        let gb = st.app(g, vec![b]);
        // ~q(a, Y) with Y := g(b) (bank 1)
        let mut u = Unifier::default();
        u.reset(2, 1);
        let (x, y) = (st.var(0), st.var(1));
        assert!(u.unify(&st, y, 0, x, 1) && u.unify(&st, x, 1, gb, 1));
        let mut w = Weigher::new(Weights { fw: 2, pm: 30, ..Weights::default() }, None);
        // 2 (q) + 2 (a) + 4 (g(b))
        assert_eq!(w.lit_under(&st, &u, lits[1], 0, false, 0), 8);
        // p(f(X, a), eps): 2 + 2 + 1 + 2 + (2 + 1), three times
        assert_eq!(w.lit_under(&st, &u, lits[0], 0, false, 0), 30);
        // g and b are foreign to a goal ~ q(a, Y)
        let goal = goal_symbols(&st, [&lits[1..]]);
        let mut w = Weigher::new(Weights { cm: 30, ..Weights::default() }, goal);
        assert_eq!(w.lit_under(&st, &u, lits[1], 0, true, 0), 8);
        assert_eq!(w.far_under(&st, &u, lits[1], 0), 2);
    }

    /// On random literals under random unifiers, the walk of each (term,
    /// bank) once gives the weight and the foreign symbols of the walk of
    /// the tree; and a literal whose instance is a tree of more than 2^40
    /// symbols is weighed at once.
    #[test]
    fn shared_walks_under_a_unifier_weigh_as_trees() {
        use crate::unify::tests::{eps_symbol, next, pool};
        let mut st = Store::new();
        let pool = pool(&mut st, 0x853c49e6748fea9b, 2000);
        let (p, q) = (st.sym("p", 2, true), st.sym("q", 1, true));
        let goal_lit = (st.atom(q, vec![pool[3]]), true);
        let goal = goal_symbols(&st, [&[goal_lit][..]]);
        let ws = Weights { fw: 2, vw: 3, ew: 5, pm: 15, ml: 20, cm: 30, nwc: 10 };
        let mut w = Weigher::new(ws, goal);
        let mut seed = 0x9e3779b97f4a7c15;
        let (mut u, mut trees) = (Unifier::new(4, 4), 0);
        for case in 0..1000 {
            u.reset(4, 4);
            for _ in 0..next(&mut seed, 4) {
                let v = st.var(next(&mut seed, 4) as u32);
                let t = pool[next(&mut seed, pool.len())];
                let (bv, bt) = (next(&mut seed, 2) as u8, next(&mut seed, 2) as u8);
                let m = u.mark();
                if !u.unify(&st, v, bv, t, bt) {
                    u.undo(m);
                }
            }
            let args = vec![pool[next(&mut seed, pool.len())], pool[next(&mut seed, pool.len())]];
            let l = (st.atom(p, args), case % 2 == 0);
            let b = next(&mut seed, 2) as u8;
            w.steps = 0;
            let tree = w.lit(&st, l, Some((&u, b)));
            let shared = w.lit_shared(&st, &u, l, b);
            // unless the walk of the tree was given up
            if w.steps <= LARGE {
                assert_eq!(tree, shared, "{case}");
                trees += 1;
            }
            assert_eq!(w.lit_walk(&st, &u, l, b), shared);
        }
        assert!(trees >= 500, "too few instances walked as trees: {trees}");
        // p(X) with X bound to ten epsilon terms of arity 16 nested over Y
        let e = eps_symbol(&mut st, 16);
        let y = st.var(1);
        let n = (0..10).fold(y, |n, _| st.app(e, vec![n; 16]));
        let (x, p1) = (st.var(0), st.sym("p", 1, true));
        let l = (st.atom(p1, vec![x]), false);
        u.reset(1, 2);
        assert!(u.unify(&st, x, 0, n, 1));
        // p, ten epsilon symbols and Y, times ten; all but Y foreign
        assert_eq!(w.lit_walk(&st, &u, l, 0), ((2 * 30 + 10 * 5 * 30 + 3 * 10) * 10, 11));
        assert_eq!(w.far_under(&st, &u, l, 0), 11);
    }

    /// Walks given up after a few steps, as they are after `LARGE` steps
    /// out of the tests (or `EPS_WALK` in a problem with epsilon terms of
    /// its own), then walked again by `lit_shared`, give the weight and the
    /// foreign symbols of the walk of the tree that is never given up, on
    /// random literals under random unifiers.
    #[test]
    fn walks_given_up_weigh_as_trees() {
        use crate::unify::tests::{next, pool};
        let mut st = Store::new();
        let pool = pool(&mut st, 0x853c49e6748fea9b, 2000);
        let (p, q) = (st.sym("p", 2, true), st.sym("q", 1, true));
        let goal_lit = (st.atom(q, vec![pool[3]]), true);
        let goal = goal_symbols(&st, [&[goal_lit][..]]);
        let ws = Weights { fw: 2, vw: 3, ew: 5, pm: 15, ml: 20, cm: 30, nwc: 10 };
        let mut w = Weigher::new(ws, goal);
        let mut seed = 0x2545f4914f6cdd1d;
        let mut u = Unifier::new(4, 4);
        let mut foreign = 0;
        for case in 0..1000 {
            u.reset(4, 4);
            for _ in 0..1 + next(&mut seed, 4) {
                let v = st.var(next(&mut seed, 4) as u32);
                let t = pool[next(&mut seed, pool.len())];
                let (bv, bt) = (next(&mut seed, 2) as u8, next(&mut seed, 2) as u8);
                let m = u.mark();
                if !u.unify(&st, v, bv, t, bt) {
                    u.undo(m);
                }
            }
            let args = vec![pool[next(&mut seed, pool.len())], pool[next(&mut seed, pool.len())]];
            let l = (st.atom(p, args), case % 2 == 0);
            let b = next(&mut seed, 2) as u8;
            WALK_ABOVE.set(u32::MAX);
            let tree = w.lit_walk(&st, &u, l, b);
            WALK_ABOVE.set([0, 3, 30, 300][next(&mut seed, 4)]);
            let given_up = w.lit_walk(&st, &u, l, b);
            WALK_ABOVE.set(LARGE);
            assert_eq!(tree, given_up, "{case}");
            st.per_occurrence = true;
            let eps = w.lit_walk(&st, &u, l, b);
            st.per_occurrence = false;
            assert_eq!(tree, eps, "{case}");
            foreign += (tree.1 >= 2) as u32;
        }
        assert!(foreign >= 200, "{foreign} with foreign symbols");
    }

    /// A ground term of 2^32 tenths or more weighs the same the first time
    /// and once remembered. So a walk under a unifier given up after
    /// `EPS_WALK` steps (with epsilon terms of the problem's own), whose
    /// restart meets the ground terms its first part weighed, gives the
    /// weight of the walk that is never given up.
    #[test]
    fn heavy_ground_terms_weigh_the_same_once_remembered() {
        let mut st = Store::new();
        let (p, g, h) = (st.sym("p", 2, true), st.sym("g", 2, false), st.sym("h", 2, false));
        let a = st.sym("a", 0, false);
        let a = st.app(a, vec![]);
        // ground: g(d, d) 28 times from a, 2^29 - 1 symbols; and 33 times
        let nest = |st: &mut Store, k: u32| (0..k).fold(a, |d, _| st.app(g, vec![d, d]));
        let (big, huge) = (nest(&mut st, 28), nest(&mut st, 33));
        // not ground: h(n, n) 9 times from Z, a walk of 1023 steps
        let z = st.var(2);
        let n = (0..9).fold(z, |d, _| st.app(h, vec![d, d]));
        let (x, y) = (st.var(0), st.var(1));
        let l = (st.atom(p, vec![x, y]), true);
        let ws = Weights { fw: 2, ..Weights::default() };
        // in tenths: p, g(..) and h(..) over Z; positive; in units, rounded
        let gw = ((1u64 << 29) - 1) * 20;
        let exact = ((20 + gw + 511 * 20 + 512 * 10) * 10 + 50) / 100;
        assert!(gw > u32::MAX as u64 && exact < u32::MAX as u64);
        let pba = st.atom(p, vec![big, a]);
        let mut u = Unifier::new(3, 3);
        for (t, weight) in [(big, exact as u32), (huge, u32::MAX)] {
            u.reset(3, 3);
            assert!(u.unify(&st, x, 0, t, 1) && u.unify(&st, y, 0, n, 1));
            for per_occurrence in [false, true] {
                st.per_occurrence = per_occurrence;
                let mut w = Weigher::new(ws, None);
                assert_eq!(w.lit_under(&st, &u, l, 0, true, 0), weight, "{per_occurrence}");
                // again, every ground term remembered
                assert_eq!(w.lit_under(&st, &u, l, 0, true, 0), weight, "{per_occurrence}");
                // p(g(..), a) weighed without a unifier, after and before
                let clause = ((20 + gw + 20) * 10 + 50) / 100;
                assert_eq!(w.clause(&st, &[(pba, true)], true, 0) as u64, clause);
                assert_eq!(Weigher::new(ws, None).clause(&st, &[(pba, true)], true, 0) as u64, clause);
            }
        }
        st.per_occurrence = false;
    }

    #[test]
    fn symbols_and_clauses_foreign_to_the_goal() {
        let mut st = Store::new();
        let lits = clause(&mut st);
        // the goal is ~ q(a, Y): p, f and the epsilon symbol are foreign
        let goal = goal_symbols(&st, [&lits[1..]]);
        assert_eq!(goal_symbols(&st, []), None);
        let mut w = Weigher::new(Weights::default(), goal.clone());
        assert_eq!(w.far(&st, &lits), 3);
        assert_eq!(w.far(&st, &lits[1..]), 0);
        let d = Weights::default();
        let w = |ws: Weights, g: bool| Weigher::new(ws, goal.clone()).clause(&st, &lits, g, 9);
        // p(f(X, a), eps): 2 + (2 + 1 + 1) + (2 + 1); ~ q(a, Y): 3
        assert_eq!(w(Weights { cm: 20, ..d }, true), 12);
        assert_eq!(w(Weights { nwc: 20, ..d }, true), 9);
        assert_eq!(w(Weights { nwc: 20, ..d }, false), 18);
        assert_eq!(w(Weights { nwc: 5, ml: 20, ..d }, false), 8);
    }
}
