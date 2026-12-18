//! Syntactic unification of terms from several clauses or schemas, kept
//! apart as *banks* of variables, so that none needs renaming. Bindings
//! can be undone back to a mark, for backtracking.

use crate::store::{Store, TermId, TermNode};
use crate::under::LARGE;
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Default)]
pub(crate) struct Unifier {
    bind: Vec<Vec<Option<(TermId, u8)>>>,
    /// The variables bound, in order, for `undo`.
    trail: Vec<(u8, u32)>,
    /// Per bank, how many of its variables are bound: a term of a bank
    /// with none holds only unbound variables of its own, so no variable
    /// of another bank occurs in it.
    nbound: Vec<u32>,
    /// Per bank, how many bindings (of any bank) point into it: while none
    /// does, no variable of it occurs in a term of another bank.
    into: Vec<u32>,
    /// Pairs of large terms already unified, and large terms already
    /// searched by the occurs check (`memoizes`): terms are shared DAGs,
    /// and walking them as trees can take exponential time.
    unified: FxHashSet<(TermId, u8, TermId, u8)>,
    searched: FxHashSet<(TermId, u8)>,
    /// The steps of the current `unify`, its occurs checks included: past
    /// `LARGE`, every term is memoized (`memoizes`).
    steps: u32,
    /// The last `unify` failed, and nothing was undone since: the pairs
    /// it put in `unified` may not be unified (debug builds only).
    #[cfg(debug_assertions)]
    failed: bool,
    /// Memoize nothing: unify as trees, for the tests.
    #[cfg(test)]
    trees: bool,
}

/// Terms at least this large are memoized by the unifier.
pub(crate) const MEMO_WEIGHT: u32 = 16;

/// The steps of a unification after which every term is memoized.
#[cfg(not(test))]
fn memo_above() -> u32 {
    LARGE
}

/// In the tests, `LARGE` unless a test sets another.
#[cfg(test)]
fn memo_above() -> u32 {
    tests::MEMO_ABOVE.get()
}

impl Unifier {
    pub(crate) fn new(n0: usize, n1: usize) -> Self {
        let mut u = Unifier::default();
        u.reset(n0, n1);
        u
    }

    /// Forget all bindings, for two banks of variables `0..n0` and `0..n1`.
    pub(crate) fn reset(&mut self, n0: usize, n1: usize) {
        self.reset_banks(&[n0, n1]);
    }

    /// Forget all bindings, for banks of variables `0..ns[b]`.
    pub(crate) fn reset_banks(&mut self, ns: &[usize]) {
        self.bind.resize_with(self.bind.len().max(ns.len()), Vec::new);
        // every bank, so that no binding is left behind the counts
        for (i, b) in self.bind.iter_mut().enumerate() {
            b.clear();
            if let Some(&n) = ns.get(i) {
                b.resize(n, None);
            }
        }
        self.nbound.clear();
        self.nbound.resize(self.bind.len(), 0);
        self.into.clear();
        self.into.resize(self.bind.len(), 0);
        self.trail.clear();
        self.unified.clear();
        #[cfg(debug_assertions)]
        {
            self.failed = false;
        }
    }

    /// Set bank `b` to variables `0..n`, unbound.
    pub(crate) fn set_bank(&mut self, b: u8, n: usize) {
        if self.bind.len() <= b as usize {
            self.bind.resize_with(b as usize + 1, Vec::new);
        }
        self.grow();
        let v = &mut self.bind[b as usize];
        for x in v.iter().flatten() {
            self.into[x.1 as usize] -= 1;
        }
        v.clear();
        v.resize(n, None);
        self.nbound[b as usize] = 0;
        self.unified.clear(); // its pairs may mention the old bank
        #[cfg(debug_assertions)]
        {
            self.failed = false;
        }
    }

    /// Counts for every bank.
    fn grow(&mut self) {
        let n = self.bind.len();
        if self.nbound.len() < n {
            self.nbound.resize(n, 0);
        }
        if self.into.len() < n {
            self.into.resize(n, 0);
        }
    }

    pub(crate) fn mark(&self) -> usize {
        self.trail.len()
    }

    /// Undo the bindings made since `mark`.
    pub(crate) fn undo(&mut self, mark: usize) {
        if self.trail.len() > mark {
            for (b, v) in self.trail.drain(mark..) {
                // counted only if bound still (`set_bank` may have cleared it)
                if let Some((_, b2)) = self.bind[b as usize][v as usize].take() {
                    self.nbound[b as usize] -= 1;
                    self.into[b2 as usize] -= 1;
                }
            }
        }
        // its pairs may rely on undone bindings, or have failed to unify
        self.unified.clear();
        #[cfg(debug_assertions)]
        {
            self.failed = false;
        }
    }

    pub(crate) fn deref(&self, st: &Store, mut t: TermId, mut b: u8) -> (TermId, u8) {
        while let Some(v) = st.is_var(t) {
            match self.bind[b as usize].get(v as usize).copied().flatten() {
                Some((t2, b2)) => {
                    t = t2;
                    b = b2;
                }
                None => break,
            }
        }
        (t, b)
    }

    pub(crate) fn occurs(&mut self, st: &Store, v: u32, bv: u8, t: TermId, bt: u8) -> bool {
        self.searched.clear();
        self.occurs_in(st, v, bv, t, bt)
    }

    pub(crate) fn occurs_in(&mut self, st: &Store, v: u32, bv: u8, t: TermId, bt: u8) -> bool {
        self.steps = self.steps.saturating_add(1);
        let (t, bt) = self.deref(st, t, bt);
        if st.is_ground(t) {
            return false;
        }
        match &st.terms[t as usize].node {
            TermNode::Var(w) => *w == v && bt == bv,
            TermNode::App(_, args) => {
                if self.memoizes(st, t) && !self.searched.insert((t, bt)) {
                    return false; // searched before, without success
                }
                let n = args.len();
                (0..n).any(|i| {
                    let a = match &st.terms[t as usize].node {
                        TermNode::App(_, args) => args[i],
                        TermNode::Var(_) => unreachable!(),
                    };
                    self.occurs_in(st, v, bv, a, bt)
                })
            }
        }
    }

    /// Unify `a` (bank `ba`) with `b` (bank `bb`). After `false`, the
    /// bindings made before the failure stay, and so do pairs remembered as
    /// unified that may not be: `undo`, `reset_banks` or `set_bank` must
    /// come before the next call (debug builds check it).
    #[inline]
    pub(crate) fn unify(&mut self, st: &Store, a: TermId, ba: u8, b: TermId, bb: u8) -> bool {
        #[cfg(debug_assertions)]
        assert!(!self.failed, "unify after a failed unify, with nothing undone");
        self.steps = 0;
        let ok = self.unify_in(st, a, ba, b, bb);
        #[cfg(debug_assertions)]
        {
            self.failed = !ok;
        }
        ok
    }

    /// Is term `t` memoized? If it weighs `MEMO_WEIGHT` or more; with
    /// epsilon terms of the input (`Store::per_occurrence`), also if it is
    /// that large as a tree. An epsilon term weighs one over its largest
    /// argument, so a nest of such terms over shared arguments weighs
    /// little but can be a huge tree. Without them, the terms memoized are
    /// those that always were, until the unification has taken more than
    /// `LARGE` steps: then every term is. Small terms bound to each other
    /// make instances that are huge trees, as `X0 := h(X1, X1)`, ...,
    /// `X39 := h(X40, X40)`. Memoizing more terms gives the same result and
    /// the same bindings, as every pair met again was unified.
    fn memoizes(&self, st: &Store, t: TermId) -> bool {
        #[cfg(test)]
        if self.trees {
            return false;
        }
        let info = &st.terms[t as usize];
        info.weight >= MEMO_WEIGHT
            || st.per_occurrence && info.size >= MEMO_WEIGHT
            || self.steps > memo_above()
    }

    fn unify_in(&mut self, st: &Store, a: TermId, ba: u8, b: TermId, bb: u8) -> bool {
        self.steps = self.steps.saturating_add(1);
        let (a, ba) = self.deref(st, a, ba);
        let (b, bb) = self.deref(st, b, bb);
        if a == b && (ba == bb || st.is_ground(a)) {
            return true;
        }
        if let Some(v) = st.is_var(a) {
            // `v` cannot occur in `b` if `b`'s bank has no bound variable,
            // or if no binding leads into `v`'s bank
            self.grow();
            let fresh = bb != ba && (self.nbound[bb as usize] == 0 || self.into[ba as usize] == 0);
            if !fresh && self.occurs(st, v, ba, b, bb) {
                return false;
            }
            self.bind[ba as usize][v as usize] = Some((b, bb));
            self.nbound[ba as usize] += 1;
            self.into[bb as usize] += 1;
            self.trail.push((ba, v));
            return true;
        }
        if st.is_var(b).is_some() {
            return self.unify_in(st, b, bb, a, ba);
        }
        match (&st.terms[a as usize].node, &st.terms[b as usize].node) {
            (TermNode::App(f, xs), TermNode::App(g, ys)) => {
                if f != g || (st.is_ground(a) && st.is_ground(b)) {
                    return false; // distinct ground terms, or symbol clash
                }
                let big = self.memoizes(st, a) || self.memoizes(st, b);
                if big && !self.unified.insert((a, ba, b, bb)) {
                    return true; // done before, and its bindings are still there
                }
                xs.iter().zip(ys.iter()).all(|(&x, &y)| self.unify_in(st, x, ba, y, bb))
            }
            _ => false,
        }
    }

    /// `resolve`, building each subterm once: `memo` holds the subterms
    /// built so far under the current bindings.
    pub(crate) fn resolve_memo(
        &self,
        st: &mut Store,
        t: TermId,
        b: u8,
        names: &mut FxHashMap<(u32, u8), u32>,
        memo: &mut FxHashMap<(TermId, u8), TermId>,
    ) -> TermId {
        if st.is_ground(t) {
            return t;
        }
        let (t, b) = self.deref(st, t, b);
        if st.is_ground(t) {
            return t;
        }
        let (f, n) = match &st.terms[t as usize].node {
            TermNode::Var(v) => {
                let k = names.len() as u32;
                let id = *names.entry((*v, b)).or_insert(k);
                return st.var(id);
            }
            TermNode::App(f, args) => (*f, args.len()),
        };
        if let Some(&r) = memo.get(&(t, b)) {
            return r;
        }
        let mut new = Vec::with_capacity(n);
        for i in 0..n {
            let a = match &st.terms[t as usize].node {
                TermNode::App(_, args) => args[i],
                TermNode::Var(_) => unreachable!(),
            };
            new.push(self.resolve_memo(st, a, b, names, memo));
        }
        let r = st.app(f, new);
        memo.insert((t, b), r);
        r
    }

    /// `t` (of bank `b`) under the unifier, with the remaining variables
    /// renumbered in order of first occurrence.
    pub(crate) fn resolve(
        &self,
        st: &mut Store,
        t: TermId,
        b: u8,
        names: &mut FxHashMap<(u32, u8), u32>,
    ) -> TermId {
        if st.is_ground(t) {
            return t;
        }
        let (t, b) = self.deref(st, t, b);
        match st.terms[t as usize].node.clone() {
            TermNode::Var(v) => {
                let n = names.len() as u32;
                let id = *names.entry((v, b)).or_insert(n);
                st.var(id)
            }
            TermNode::App(f, args) => {
                let new: Vec<TermId> = args.iter().map(|&a| self.resolve(st, a, b, names)).collect();
                st.app(f, new)
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::store::SymId;
    use crate::under::tests::shared_terms;
    use std::cell::Cell;

    thread_local! {
        /// The steps of a unification after which every term is memoized.
        pub(super) static MEMO_ABOVE: Cell<u32> = const { Cell::new(LARGE) };
    }

    /// A random number below `m`.
    pub(crate) fn next(seed: &mut u64, m: usize) -> usize {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        (*seed % m as u64) as usize
    }

    /// An epsilon symbol of arity `n`: that of `eps x. r(x, Y, .., Y)`, one
    /// parameter per occurrence of `Y`.
    pub(crate) fn eps_symbol(st: &mut Store, n: usize) -> SymId {
        let r = st.sym("r", n as u32 + 1, true);
        let (x, y) = (st.var(100), st.var(1));
        let mut args = vec![x];
        args.resize(n + 1, y);
        let a = st.atom(r, args);
        let body = st.f_atom(a);
        let per_occurrence = std::mem::replace(&mut st.per_occurrence, true);
        let e = st.epsilon(100, body, true);
        st.per_occurrence = per_occurrence;
        match st.terms[e as usize].node {
            TermNode::App(f, _) => f,
            TermNode::Var(_) => unreachable!(),
        }
    }

    /// The random terms of `shared_terms`, then epsilon terms of arity 3
    /// over the variables 0 to 3, the light ones of those terms and each
    /// other: these weigh less than `MEMO_WEIGHT`, but are often large as
    /// trees. None is larger than `max` as a tree.
    pub(crate) fn pool(st: &mut Store, seed: u64, max: u32) -> Vec<TermId> {
        let mut pool = shared_terms(st, seed, 200, max);
        let e = eps_symbol(st, 3);
        let mut small: Vec<TermId> = (0..4).map(|v| st.var(v)).collect();
        small.extend(pool.iter().copied().filter(|&t| st.terms[t as usize].weight < 8));
        let mut eps = small.clone();
        let mut seed = seed | 1;
        while pool.len() < 500 {
            let mut args = Vec::new();
            for _ in 0..3 {
                args.push(match next(&mut seed, 4) {
                    0 => small[next(&mut seed, small.len())],
                    1 => eps[eps.len() - 1 - next(&mut seed, eps.len().min(8))],
                    _ => eps[next(&mut seed, eps.len())],
                });
            }
            let t = st.app(e, args);
            let info = &st.terms[t as usize];
            if info.size <= max && info.weight < MEMO_WEIGHT && !pool.contains(&t) {
                pool.push(t);
                eps.push(t);
            }
        }
        pool
    }

    /// `t` with some of its variables replaced by terms of `pool`.
    pub(crate) fn instance(st: &mut Store, t: TermId, pool: &[TermId], seed: &mut u64) -> TermId {
        let vals: Vec<Option<TermId>> =
            (0..4).map(|_| (next(seed, 2) == 0).then(|| pool[next(seed, pool.len())])).collect();
        let env = |v: u32| vals.get(v as usize).copied().flatten();
        st.subst_term(t, &env, &mut FxHashMap::default())
    }

    /// On random shared terms under random bindings, the unifier with its
    /// memo gives the result and the trail of the unifier that walks terms
    /// as trees, and the same instances; with epsilon terms of the input,
    /// where it memoizes more, and without.
    #[test]
    fn memo_agrees_with_tree() {
        let mut st = Store::new();
        let pool = pool(&mut st, 0x2545f4914f6cdd1d, 20_000);
        // the terms that only the size makes memoized
        let light = |t: &&TermId| st.terms[**t as usize].weight < MEMO_WEIGHT;
        let n = pool.iter().filter(light).filter(|&&t| st.terms[t as usize].size >= 100).count();
        assert!(n >= 100, "too few light terms large as trees: {n}");
        let mut seed = 0x9e3779b97f4a7c15;
        let (mut unified, mut memoized) = (0, 0);
        for per_occurrence in [false, true] {
            st.per_occurrence = per_occurrence;
            let mut us = [Unifier::new(4, 4), Unifier { trees: true, ..Unifier::new(4, 4) }];
            for case in 0..1000 {
                us.iter_mut().for_each(|u| u.reset(4, 4));
                // a few bindings first, some within a bank
                for _ in 0..next(&mut seed, 3) {
                    let v = st.var(next(&mut seed, 4) as u32);
                    let t = pool[next(&mut seed, pool.len())];
                    let (bv, bt) = (next(&mut seed, 2) as u8, next(&mut seed, 2) as u8);
                    let ok = us.each_ref().map(|u| u.mark());
                    let r = [0, 1].map(|i| us[i].unify(&st, v, bv, t, bt));
                    assert_eq!(r[0], r[1]);
                    assert_eq!(us[0].trail, us[1].trail);
                    if !r[0] {
                        (0..2).for_each(|i| us[i].undo(ok[i]));
                    }
                }
                let s = pool[next(&mut seed, pool.len())];
                let t = match case % 4 {
                    0 => pool[next(&mut seed, pool.len())],
                    1 => s,
                    _ => instance(&mut st, s, &pool, &mut seed),
                };
                let (s, t) = if case % 8 < 4 { (s, t) } else { (t, s) };
                let r = [0, 1].map(|i| us[i].unify(&st, s, 0, t, 1));
                assert_eq!(r[0], r[1], "{} and {}", st.show_term(s), st.show_term(t));
                assert_eq!(us[0].trail, us[1].trail);
                memoized += us[0].unified.len() + us[0].searched.len();
                if r[0] {
                    unified += 1;
                    let mut inst = [(0, 0); 2];
                    for (i, u) in us.iter().enumerate() {
                        let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
                        let x = u.resolve_memo(&mut st, s, 0, &mut names, &mut memo);
                        inst[i] = (x, u.resolve_memo(&mut st, t, 1, &mut names, &mut memo));
                    }
                    assert_eq!(inst[0], inst[1]);
                    assert_eq!(inst[0].0, inst[0].1);
                }
            }
        }
        assert!(unified >= 500 && memoized >= 10_000, "too little tested: {unified} unified, {memoized}");
    }

    /// A nest of ten epsilon terms of arity 16 over a variable weighs 11,
    /// less than `MEMO_WEIGHT`, but its tree has more than 2^40 symbols.
    /// With epsilon terms of the input, it is unified with an instance or
    /// with itself, and searched by the occurs check, at once.
    #[test]
    fn unifies_epsilon_nests_once() {
        let mut st = Store::new();
        let e = eps_symbol(&mut st, 16);
        st.per_occurrence = true;
        let a = st.sym("a", 0, false);
        let (a, x, y, z) = (st.app(a, vec![]), st.var(0), st.var(1), st.var(2));
        let mut nest = |t: TermId| (0..10).fold(t, |d, _| st.app(e, vec![d; 16]));
        let (dx, dy, da) = (nest(x), nest(y), nest(a));
        let info = &st.terms[dx as usize];
        assert!(info.weight == 11 && info.size == u32::MAX);
        let mut u = Unifier::new(3, 3);
        // X := a
        assert!(u.unify(&st, dx, 0, da, 1));
        assert_eq!(u.trail, [(0, 0)]);
        // X := Y of the other bank, then Y := a in it
        u.reset(3, 3);
        assert!(u.unify(&st, dx, 0, dy, 1) && u.unify(&st, dy, 1, da, 0));
        assert_eq!(u.trail, [(0, 0), (1, 1)]);
        let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
        assert_eq!(u.resolve_memo(&mut st, dx, 0, &mut names, &mut memo), da);
        // Z does not occur in the nest over X of its bank, X does
        u.reset(3, 3);
        assert!(u.unify(&st, z, 0, dx, 0));
        u.reset(3, 3);
        assert!(!u.unify(&st, x, 0, dx, 0));
    }

    /// Past a few steps every term is memoized, as past `LARGE` steps out
    /// of the tests: on random shared terms under random bindings, with
    /// and without epsilon terms of the input, the result, the trail and
    /// the instances are those of the unifier that walks terms as trees.
    #[test]
    fn memo_past_large_steps_agrees_with_tree() {
        let mut st = Store::new();
        let pool = pool(&mut st, 0x6c8e9cf570932bd5, 20_000);
        let mut seed = 0x2545f4914f6cdd1d;
        let (mut unified, mut memoized) = (0, 0);
        for per_occurrence in [false, true] {
            st.per_occurrence = per_occurrence;
            let mut us = [Unifier::new(4, 4), Unifier { trees: true, ..Unifier::new(4, 4) }];
            for case in 0..1000 {
                MEMO_ABOVE.set([0, 2, 20, 200][next(&mut seed, 4)]);
                us.iter_mut().for_each(|u| u.reset(4, 4));
                // bindings first, some within a bank, some to each other
                for _ in 0..1 + next(&mut seed, 4) {
                    let v = st.var(next(&mut seed, 4) as u32);
                    let t = match next(&mut seed, 3) {
                        0 => st.var(next(&mut seed, 4) as u32),
                        _ => pool[next(&mut seed, pool.len())],
                    };
                    let (bv, bt) = (next(&mut seed, 2) as u8, next(&mut seed, 2) as u8);
                    let m = us.each_ref().map(|u| u.mark());
                    let r = [0, 1].map(|i| us[i].unify(&st, v, bv, t, bt));
                    assert_eq!(r[0], r[1]);
                    assert_eq!(us[0].trail, us[1].trail);
                    if !r[0] {
                        (0..2).for_each(|i| us[i].undo(m[i]));
                    }
                }
                let s = pool[next(&mut seed, pool.len())];
                let t = match case % 4 {
                    0 => pool[next(&mut seed, pool.len())],
                    1 => s,
                    _ => instance(&mut st, s, &pool, &mut seed),
                };
                let (s, t) = if case % 8 < 4 { (s, t) } else { (t, s) };
                let r = [0, 1].map(|i| us[i].unify(&st, s, 0, t, 1));
                assert_eq!(r[0], r[1], "{} and {}", st.show_term(s), st.show_term(t));
                assert_eq!(us[0].trail, us[1].trail);
                memoized += us[0].unified.len();
                if r[0] {
                    unified += 1;
                    let mut inst = [(0, 0); 2];
                    for (i, u) in us.iter().enumerate() {
                        let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
                        let x = u.resolve_memo(&mut st, s, 0, &mut names, &mut memo);
                        inst[i] = (x, u.resolve_memo(&mut st, t, 1, &mut names, &mut memo));
                    }
                    assert_eq!(inst[0], inst[1]);
                }
            }
        }
        MEMO_ABOVE.set(LARGE);
        assert!(unified >= 500 && memoized >= 10_000, "too little tested: {unified} unified, {memoized}");
    }

    /// Small terms bound to each other, `X0 := h(X1, X1)`, ..., `X39 :=
    /// h(X40, X40)`, make an instance of 2^40 leaves, without epsilon
    /// terms: it is unified with another such instance, and searched by
    /// the occurs check, at once.
    #[test]
    fn unifies_instances_of_small_terms_once() {
        let mut st = Store::new();
        let (h, a) = (st.sym("h", 2, false), st.sym("a", 0, false));
        let a = st.app(a, vec![]);
        // X0 .. X40 in bank 0, Y0 .. Y40 in bank 1, then W and V
        let chain = |st: &mut Store, u: &mut Unifier, b: u8| {
            for i in 0..40 {
                let (x, y) = (st.var(i), st.var(i + 1));
                let hyy = st.app(h, vec![y, y]);
                assert!(u.unify(st, x, b, hyy, b));
            }
        };
        let (x0, x40, w, v) = (st.var(0), st.var(40), st.var(41), st.var(42));
        let mut u = Unifier::new(43, 43);
        chain(&mut st, &mut u, 0);
        chain(&mut st, &mut u, 1);
        assert!(u.unify(&st, x40, 0, a, 0));
        // Y40 := a, at the first leaf
        let m = u.mark();
        assert!(u.unify(&st, x0, 0, x0, 1));
        assert_eq!(u.trail[m..], [(1, 40)]);
        // W does not occur in the instance of X0, of bank 0: searched whole
        assert!(u.unify(&st, w, 0, x0, 0));
        // V := h(X0, V) of bank 1: found after the instance of X0
        let hv = st.app(h, vec![x0, v]);
        let m = u.mark();
        assert!(!u.unify(&st, v, 1, hv, 1));
        u.undo(m);
        assert!(u.unify(&st, v, 1, hv, 0));
    }

    /// After a failure, `unify` must wait for an `undo` (or a reset).
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "unify after a failed unify")]
    fn a_failed_unify_is_undone_before_the_next() {
        let mut st = Store::new();
        let (a, b) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b, x) = (st.app(a, vec![]), st.app(b, vec![]), st.var(0));
        let mut u = Unifier::new(1, 1);
        let m = u.mark();
        assert!(!u.unify(&st, a, 0, b, 1));
        u.undo(m);
        assert!(u.unify(&st, x, 0, a, 1) && !u.unify(&st, x, 0, b, 1));
        u.unify(&st, x, 0, a, 1);
    }
}
