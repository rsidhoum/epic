//! Syntactic unification of terms from several clauses or schemas, kept
//! apart as *banks* of variables, so that none needs renaming. Bindings
//! can be undone back to a mark, for backtracking.

use crate::store::{Store, TermId, TermNode};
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
    /// searched by the occurs check: terms are shared DAGs, and walking
    /// them as trees can take exponential time.
    unified: FxHashSet<(TermId, u8, TermId, u8)>,
    searched: FxHashSet<(TermId, u8)>,
}

/// Terms at least this large are memoized by the unifier.
pub(crate) const MEMO_WEIGHT: u32 = 16;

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
            self.unified.clear(); // its pairs may rely on undone bindings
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
        let (t, bt) = self.deref(st, t, bt);
        if st.is_ground(t) {
            return false;
        }
        match &st.terms[t as usize].node {
            TermNode::Var(w) => *w == v && bt == bv,
            TermNode::App(_, args) => {
                if st.terms[t as usize].weight >= MEMO_WEIGHT && !self.searched.insert((t, bt)) {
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

    pub(crate) fn unify(&mut self, st: &Store, a: TermId, ba: u8, b: TermId, bb: u8) -> bool {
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
            return self.unify(st, b, bb, a, ba);
        }
        match (&st.terms[a as usize].node, &st.terms[b as usize].node) {
            (TermNode::App(f, xs), TermNode::App(g, ys)) => {
                if f != g || (st.is_ground(a) && st.is_ground(b)) {
                    return false; // distinct ground terms, or symbol clash
                }
                let big = st.terms[a as usize].weight >= MEMO_WEIGHT || st.terms[b as usize].weight >= MEMO_WEIGHT;
                if big && !self.unified.insert((a, ba, b, bb)) {
                    return true; // done before, and its bindings are still there
                }
                xs.iter().zip(ys.iter()).all(|(&x, &y)| self.unify(st, x, ba, y, bb))
            }
            _ => false,
        }
    }

    /// The bindings of banks `0..n`, to rebuild the substitution later.
    pub(crate) fn snapshot(&self, n: usize) -> Box<[Box<[Option<(TermId, u8)>]>]> {
        self.bind[..n].iter().map(|b| b.clone().into_boxed_slice()).collect()
    }

    pub(crate) fn from_snapshot(banks: &[Box<[Option<(TermId, u8)>]>]) -> Self {
        let nbound = banks.iter().map(|b| b.iter().filter(|x| x.is_some()).count() as u32).collect();
        let mut into = vec![0u32; banks.len()];
        for &(_, b2) in banks.iter().flat_map(|b| b.iter().flatten()) {
            if into.len() <= b2 as usize {
                into.resize(b2 as usize + 1, 0);
            }
            into[b2 as usize] += 1;
        }
        Unifier { bind: banks.iter().map(|b| b.to_vec()).collect(), nbound, into, ..Default::default() }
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
    pub(crate) fn resolve(&self, st: &mut Store, t: TermId, b: u8, names: &mut FxHashMap<(u32, u8), u32>) -> TermId {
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
