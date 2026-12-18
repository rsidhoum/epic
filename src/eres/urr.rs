//! Unit-resulting resolution (`urr`), as Vampire's URResolution: a clause
//! of `n` literals, the nucleus, and active unit clauses that resolve away
//! all its literals but one, at once, give that literal under the unifier,
//! a unit clause; units that resolve away all of them give the empty
//! clause. It is an inference beside resolution, blind to selection and
//! the order, as in Vampire.
//!
//! The nucleus is in bank 0 of the unifier, each unit in a bank of its own
//! (a unit may be used for several literals), so no variable is renamed.
//! The result is a derived clause from the nucleus and the units at the
//! values of their variables: it follows from them by `n - 1` (or `n`)
//! resolution steps, so `make` justifies it as any resolvent.
//!
//! A clause given is a nucleus with the active units; a unit given also
//! resolves a literal of every active clause it may, which is then a
//! nucleus with the active units for its other literals. The literals are
//! taken the heaviest first; once at most one of those left has variables
//! under the unifier, any unit of a literal gives the same result, so only
//! the first is tried, as Vampire does. Equations are not resolved on with
//! native equality. Nothing is done in a higher-order problem: every atom
//! is `holds(..)`, so a unit such as `holds(X, Y)` resolves with every
//! negative literal (`ho-cantor.p` with `eres:lam:urr` made half a million
//! of them in two seconds, and lost its proof).

use super::*;
use crate::rewrite::Premise;
use crate::store::TermNode;
use crate::under::LARGE;
use std::cmp::Reverse;

/// The most literals of a nucleus: each unit takes a bank of the unifier.
const URR_LITS: usize = 32;

/// The most unifications with units that the inferences of one given
/// clause may try: the units of a nucleus with many literals may combine
/// in very many ways, and the search is not interrupted while a clause is
/// given.
const URR_STEPS: usize = 10_000;

/// A result: its literals, its premises at the values of their variables,
/// the number of its variables, its premises.
type Found = (Vec<Lit>, Vec<Premise>, u32, Vec<u32>);

impl Eres {
    /// With `urr`, clause `g`, given and made: index it, then make its
    /// unit-resulting inferences as the nucleus and, if it is a unit, as a
    /// unit that resolves a literal of an active nucleus.
    pub(super) fn unit_resulting(&mut self, st: &mut Store, g: u32) {
        let lits = self.clauses[g as usize].lits.clone();
        if lits.len() == 1 {
            if self.urr_resolvable(st, lits[0]) {
                let (a, s) = lits[0];
                let fp = fingerprint(st, &st.atoms[a as usize].args);
                self.urr_units
                    .entry((st.atoms[a as usize].pred, s))
                    .or_insert_with(Index::new)
                    .insert(&fp, g);
            }
        } else {
            for (i, &(a, s)) in lits.iter().enumerate() {
                if self.urr_resolvable(st, (a, s)) {
                    let slot = self.urr_slots.len() as u32;
                    self.urr_slots.push((g, i as u32));
                    let fp = fingerprint(st, &st.atoms[a as usize].args);
                    self.urr_lits
                        .entry((st.atoms[a as usize].pred, s))
                        .or_insert_with(Index::new)
                        .insert(&fp, slot);
                }
            }
        }
        let mut found = Vec::new();
        let mut steps = URR_STEPS;
        self.nucleus(st, g, None, &mut steps, &mut found);
        if lits.len() == 1 && self.urr_resolvable(st, lits[0]) {
            let (a, s) = lits[0];
            let mut slots = Vec::new();
            if let Some(idx) = self.urr_lits.get(&(st.atoms[a as usize].pred, !s)) {
                idx.unifiable(&fingerprint(st, &st.atoms[a as usize].args), &mut slots);
            }
            slots.sort_unstable();
            for s in slots {
                let (d, j) = self.urr_slots[s as usize];
                if steps > 0 && !self.clauses[d as usize].dead {
                    self.nucleus(st, d, Some((j as usize, g)), &mut steps, &mut found);
                }
            }
        }
        if steps == 0 {
            self.stats.urr_out += 1;
        }
        for (lits, pv, n, parents) in found {
            self.stats.generated += 1;
            self.stats.urr += 1;
            let first = self.clauses.len() as u32;
            self.derive(st, lits, pv, n);
            if self.opts.orphans {
                for p in parents {
                    self.children.entry(p).or_default().extend(first..self.clauses.len() as u32);
                }
            }
        }
    }

    /// May literal `l` be resolved away by a unit? Not an equation, with
    /// native equality.
    fn urr_resolvable(&self, st: &Store, l: Lit) -> bool {
        Some(st.atoms[l.0 as usize].pred) != self.eq_pred()
    }

    /// The unit-resulting inferences with nucleus `c`, into `found`; with
    /// `first` = (j, u), its literal `j` is resolved by unit `u` first.
    fn nucleus(
        &mut self,
        st: &mut Store,
        c: u32,
        first: Option<(usize, u32)>,
        steps: &mut usize,
        found: &mut Vec<Found>,
    ) {
        let x = &self.clauses[c as usize];
        let (lits, nvars) = (x.lits.clone(), x.nvars as usize);
        if lits.len() > URR_LITS {
            return;
        }
        // a literal that no unit resolves can only be the one left
        let mut left = None;
        let mut order = Vec::new();
        for (i, &l) in lits.iter().enumerate() {
            if first.is_some_and(|f| f.0 == i) {
                continue;
            }
            if self.urr_resolvable(st, l) {
                order.push(i);
            } else if left.is_none() && lits.len() > 1 {
                left = Some(i);
            } else {
                return;
            }
        }
        // the heaviest first, as Vampire takes them: weight less variables
        let goodness = |st: &mut Store, (a, _): Lit| {
            let mut vars = Vec::new();
            for &t in st.atoms[a as usize].args.clone().iter() {
                vars_of(st, t, &mut vars);
            }
            lit_weight(st, a) as i64 - vars.len() as i64
        };
        let keys: Vec<i64> = order.iter().map(|&i| goodness(st, lits[i])).collect();
        let mut by: Vec<(i64, usize)> = keys.into_iter().zip(order).collect();
        by.sort_by_key(|&(g, i)| (Reverse(g), i));
        let order: Vec<usize> = by.into_iter().map(|(_, i)| i).collect();
        self.u.reset_banks(&[nvars]);
        let mut used = Vec::new();
        if let Some((j, u)) = first {
            self.u.set_bank(1, self.clauses[u as usize].nvars as usize);
            if !unify_atoms(st, &mut self.u, lits[j].0, 0, self.clauses[u as usize].lits[0].0, 1) {
                return;
            }
            used.push(u);
        }
        self.urr_search(st, c, &lits, &order, 0, left, &mut used, steps, found);
    }

    /// The search of `nucleus` from its `k`-th literal in `order` on:
    /// `left` is the literal left unresolved, if chosen; `used[b]` is the
    /// unit in bank `b + 1`.
    #[allow(clippy::too_many_arguments)]
    fn urr_search(
        &mut self,
        st: &mut Store,
        c: u32,
        lits: &[Lit],
        order: &[usize],
        k: usize,
        left: Option<usize>,
        used: &mut Vec<u32>,
        steps: &mut usize,
        found: &mut Vec<Found>,
    ) {
        let Some(&i) = order.get(k) else {
            self.urr_found(st, c, lits, left, used, found);
            return;
        };
        if left.is_none() && lits.len() > 1 {
            self.urr_search(st, c, lits, order, k + 1, Some(i), used, steps, found);
        }
        let (a, s) = lits[i];
        let mut cands = Vec::new();
        if let Some(idx) = self.urr_units.get(&(st.atoms[a as usize].pred, !s)) {
            idx.unifiable(&fingerprint(st, &st.atoms[a as usize].args), &mut cands);
        }
        cands.sort_unstable();
        let first_only = self.ground_but_one(st, lits, order[k..].iter().copied().chain(left));
        let b = (used.len() + 1) as u8;
        for u in cands {
            if *steps == 0 {
                return;
            }
            *steps -= 1;
            if self.clauses[u as usize].dead {
                continue;
            }
            self.u.set_bank(b, self.clauses[u as usize].nvars as usize);
            let mark = self.u.mark();
            let unified = unify_atoms(st, &mut self.u, a, 0, self.clauses[u as usize].lits[0].0, b);
            if unified {
                used.push(u);
                self.urr_search(st, c, lits, order, k + 1, left, used, steps, found);
                used.pop();
            }
            self.u.undo(mark);
            if unified && first_only {
                return;
            }
        }
    }

    /// A result of the search: literal `left` of nucleus `c` (or none)
    /// under the unifier, from `c` and the units `used`.
    fn urr_found(
        &mut self,
        st: &mut Store,
        c: u32,
        lits: &[Lit],
        left: Option<usize>,
        used: &[u32],
        found: &mut Vec<Found>,
    ) {
        let parents: Vec<u32> = std::iter::once(c).chain(used.iter().copied()).collect();
        if self.opts.sos != Sos::Off && !parents.iter().any(|&p| self.clauses[p as usize].goal) {
            self.stats.unsupported += 1;
            return;
        }
        let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
        let mut out = Vec::new();
        if let Some(i) = left {
            out.push((resolve_atom(st, &self.u, lits[i].0, 0, &mut names, &mut memo), lits[i].1));
        }
        let n = names.len() as u32;
        let mut pv = Vec::new();
        for (b, &p) in parents.iter().enumerate() {
            let mut vals = Vec::new();
            for j in 0..self.clauses[p as usize].nvars {
                let v = st.var(j);
                vals.push(self.u.resolve_memo(st, v, b as u8, &mut names, &mut memo));
            }
            pv.push((p, vals.into_boxed_slice()));
        }
        found.push((out, pv, n, parents));
    }

    /// Do at most one of the literals `rest` of the nucleus have variables
    /// under the unifier?
    fn ground_but_one(&self, st: &Store, lits: &[Lit], rest: impl Iterator<Item = usize>) -> bool {
        let mut open = 0;
        for i in rest {
            let args = &st.atoms[lits[i].0 as usize].args;
            if !args.iter().all(|&t| ground_under(st, &self.u, t, 0)) {
                open += 1;
                if open > 1 {
                    return false;
                }
            }
        }
        true
    }
}

/// Is term `t` of bank `b` ground under the unifier? Walked as a tree,
/// unless that takes more than `LARGE` steps or meets a term larger than
/// `LARGE` as a tree: then walked again by `ground_under_dag`, which gives
/// the same. Small terms bound to each other can make an instance that is
/// a huge tree, as `X0 := h(X1, X1)`, ..., `X39 := h(X40, X40)`.
fn ground_under(st: &Store, u: &Unifier, t: TermId, b: u8) -> bool {
    let mut steps = 0;
    ground_tree(st, u, t, b, &mut steps).unwrap_or_else(|| ground_under_dag(st, u, t, b))
}

/// `ground_under` as a walk of the tree: `None` once it takes more than
/// `LARGE` steps, or meets a term larger than `LARGE` as a tree.
fn ground_tree(st: &Store, u: &Unifier, t: TermId, b: u8, steps: &mut u32) -> Option<bool> {
    *steps += 1;
    if *steps > LARGE {
        return None;
    }
    let (t, b) = u.deref(st, t, b);
    let info = &st.terms[t as usize];
    if info.ground {
        return Some(true);
    }
    if info.size > LARGE {
        return None;
    }
    match &info.node {
        TermNode::Var(_) => Some(false),
        TermNode::App(_, args) => {
            for &x in args.iter() {
                if !ground_tree(st, u, x, b, steps)? {
                    return Some(false);
                }
            }
            Some(true)
        }
    }
}

/// `ground_under` for a term large as a tree, which may be a small dag:
/// each (term, bank) found ground is kept, and not walked again.
#[cold]
#[inline(never)]
fn ground_under_dag(st: &Store, u: &Unifier, t: TermId, b: u8) -> bool {
    fn walk(st: &Store, u: &Unifier, t: TermId, b: u8, ground: &mut FxHashSet<(TermId, u8)>) -> bool {
        let (t, b) = u.deref(st, t, b);
        if st.is_ground(t) || ground.contains(&(t, b)) {
            return true;
        }
        let found = match &st.terms[t as usize].node {
            TermNode::Var(_) => false,
            TermNode::App(_, args) => args.iter().all(|&x| walk(st, u, x, b, ground)),
        };
        if found {
            ground.insert((t, b));
        }
        found
    }
    walk(st, u, t, b, &mut FxHashSet::default())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unify::tests::{next, pool};

    /// On random terms under random unifiers, the walk that keeps the
    /// (term, bank) pairs found ground answers as the walk of the tree;
    /// and a term of more than 2^40 symbols as a tree is walked at once.
    #[test]
    fn ground_under_agrees_on_dags() {
        let mut st = Store::new();
        let pool = pool(&mut st, 0x853c49e6748fea9b, 4000);
        let grounds: Vec<TermId> = pool.iter().copied().filter(|&t| st.is_ground(t)).collect();
        let mut seed = 0x9e3779b97f4a7c15;
        let mut u = Unifier::new(4, 4);
        let mut ground = 0;
        for _ in 0..2000 {
            u.reset(4, 4);
            for (b, v) in (0..2).flat_map(|b| (0..4).map(move |v| (b, v))) {
                let t = match next(&mut seed, 8) {
                    0 => continue,
                    1 => pool[next(&mut seed, pool.len())],
                    _ => grounds[next(&mut seed, grounds.len())],
                };
                let (x, m) = (st.var(v), u.mark());
                if !u.unify(&st, x, b, t, next(&mut seed, 2) as u8) {
                    u.undo(m);
                }
            }
            let (t, b) = (pool[next(&mut seed, pool.len())], next(&mut seed, 2) as u8);
            let tree = ground_under(&st, &u, t, b);
            assert_eq!(ground_under_dag(&st, &u, t, b), tree);
            ground += tree as usize;
        }
        assert!((200..=1800).contains(&ground), "{ground} ground");
        // d = g(d', d') 40 times from h(X, Y)
        let (g, h, a) = (st.sym("g", 2, false), st.sym("h", 2, false), st.sym("a", 0, false));
        let (a, x, y) = (st.app(a, vec![]), st.var(0), st.var(1));
        let hxy = st.app(h, vec![x, y]);
        let d = (0..40).fold(hxy, |d, _| st.app(g, vec![d, d]));
        u.reset(2, 0);
        assert!(u.unify(&st, x, 0, a, 1) && !ground_under(&st, &u, d, 0));
        assert!(u.unify(&st, y, 0, a, 1) && ground_under(&st, &u, d, 0));
    }

    /// Small terms bound to each other, `X0 := h(X1, X1)`, ..., `Xk :=
    /// g(a, a)`, alternately in two banks: the instance of `X0` is a tree
    /// of 2^k leaves. `ground_under` answers as the walk of the tree when
    /// that walk takes more than `LARGE` steps, and at once for k = 40.
    #[test]
    fn ground_under_gives_up_on_huge_instances() {
        fn tree(st: &Store, u: &Unifier, t: TermId, b: u8) -> bool {
            let (t, b) = u.deref(st, t, b);
            match &st.terms[t as usize].node {
                _ if st.is_ground(t) => true,
                TermNode::Var(_) => false,
                TermNode::App(_, args) => args.iter().all(|&x| tree(st, u, x, b)),
            }
        }
        let mut st = Store::new();
        let (g, h, a) = (st.sym("g", 2, false), st.sym("h", 2, false), st.sym("a", 0, false));
        let a = st.app(a, vec![]);
        let (gaa, w) = (st.app(g, vec![a, a]), st.var(50));
        for k in [15, 17, 20, 40] {
            let mut u = Unifier::new(51, 51);
            for i in 0..k {
                let (x, y) = (st.var(i), st.var(i + 1));
                let hyy = st.app(h, vec![y, y]);
                assert!(u.unify(&st, x, (i % 2) as u8, hyy, ((i + 1) % 2) as u8));
            }
            let (x0, xk) = (st.var(0), st.var(k));
            // h(X0, W): W unbound is met after the whole instance of X0
            let late = st.app(h, vec![x0, w]);
            for (value, ground) in [(None, false), (Some(gaa), true)] {
                let m = u.mark();
                if let Some(t) = value {
                    assert!(u.unify(&st, xk, (k % 2) as u8, t, 0));
                }
                for t in [x0, late] {
                    let expected = ground && t == x0;
                    assert_eq!(ground_under(&st, &u, t, 0), expected, "{k}");
                    if k <= 20 {
                        assert_eq!(tree(&st, &u, t, 0), expected);
                    }
                }
                u.undo(m);
            }
        }
    }
}
