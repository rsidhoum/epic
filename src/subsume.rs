//! Matching and subsumption, with cheap tests that one clause cannot subsume
//! another.

use crate::clausify::Lit;
use crate::store::{AtomId, Store, TermId, TermNode};
use crate::under::{LARGE, tree_size};
use rustc_hash::{FxHashMap, FxHashSet};

/// Extend `bind` so that `p` becomes `t`; `trail` gets the variables bound
/// (on failure too). A pattern larger than `LARGE` as a tree is matched as
/// the dag it may be (`match_dag`).
pub fn match_term(
    st: &Store,
    p: TermId,
    t: TermId,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
) -> bool {
    let info = &st.terms[p as usize];
    if info.ground {
        return p == t;
    }
    if info.size > LARGE {
        return match_large(st, p, t, bind, trail);
    }
    match &info.node {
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

/// As `match_term`, for atoms.
pub fn match_atom(
    st: &Store,
    p: AtomId,
    t: AtomId,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
) -> bool {
    let (pa, ta) = (&st.atoms[p as usize], &st.atoms[t as usize]);
    pa.pred == ta.pred && pa.args.iter().zip(ta.args.iter()).all(|(&a, &b)| match_term(st, a, b, bind, trail))
}

/// `match_term` for a pattern larger than `LARGE` as a tree. It is a
/// function apart, so that the walk of the small patterns, which takes
/// most of the time of subsumption, is compiled as it was without it.
#[cold]
#[inline(never)]
fn match_large(st: &Store, p: TermId, t: TermId, bind: &mut [Option<TermId>], trail: &mut Vec<u32>) -> bool {
    match_dag(st, p, t, bind, trail, &mut FxHashSet::default())
}

/// The smallest pattern, as a tree, of the pairs that `match_dag` keeps:
/// a smaller one is matched as a tree, in at most 15 steps.
const KEEP_AT_LEAST: u32 = 16;

/// `match_term` for a pattern large as a tree, which may be a small dag.
/// Within one match, the bindings only grow, and the first failure ends
/// the match. So a pair (pattern, term) matched once has all its variables
/// bound, and would match again binding nothing: `done` keeps such pairs,
/// and a pair met again is not walked again. The other pairs are visited
/// in the order of the walk of the tree, so the result, the bindings and
/// the trail are the same. The pairs of a pattern smaller than
/// `KEEP_AT_LEAST` are walked as trees, by `match_term`.
fn match_dag(
    st: &Store,
    p: TermId,
    t: TermId,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
    done: &mut FxHashSet<(TermId, TermId)>,
) -> bool {
    let info = &st.terms[p as usize];
    let TermNode::App(f, args) = &info.node else {
        return match_term(st, p, t, bind, trail);
    };
    if info.ground || info.size < KEEP_AT_LEAST {
        return match_term(st, p, t, bind, trail);
    }
    if done.contains(&(p, t)) {
        return true;
    }
    match &st.terms[t as usize].node {
        TermNode::App(g, targs) if f == g => {
            let ok = args.iter().zip(targs.iter()).all(|(&a, &b)| match_dag(st, a, b, bind, trail, done));
            if ok {
                done.insert((p, t));
            }
            ok
        }
        _ => false,
    }
}

/// A bit for each predicate and sign (bits 0-31) and for each function
/// symbol (bits 32-63) of the clause, modulo 32.
pub fn clause_mask(st: &Store, lits: &[Lit]) -> u64 {
    if tree_size(st, lits) > LARGE {
        return clause_mask_dag(st, lits);
    }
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

fn term_mask(st: &Store, t: TermId, m: &mut u64) {
    if let TermNode::App(f, args) = &st.terms[t as usize].node {
        *m |= 1u64 << (32 + f % 32);
        for &a in args.iter() {
            term_mask(st, a, m);
        }
    }
}

/// `clause_mask` for a clause large as a tree, which may be a small dag:
/// each shared subterm is visited once, without recursion. A bit set again
/// changes nothing, so the mask is the same.
fn clause_mask_dag(st: &Store, lits: &[Lit]) -> u64 {
    let mut m = 0u64;
    let mut todo = Vec::new();
    for &(a, s) in lits {
        let info = &st.atoms[a as usize];
        m |= 1u64 << ((info.pred * 2 + s as u32) % 32);
        todo.extend(info.args.iter().copied());
    }
    let mut seen = FxHashSet::default();
    while let Some(t) = todo.pop() {
        if let TermNode::App(f, args) = &st.terms[t as usize].node
            && seen.insert(t)
        {
            m |= 1u64 << (32 + f % 32);
            todo.extend(args.iter().copied());
        }
    }
    m
}

/// Literal counts by predicate and sign (buckets 0-15) and symbol counts
/// (buckets 16-31), saturating.
pub fn features(st: &Store, lits: &[Lit]) -> [u8; 32] {
    if tree_size(st, lits) > LARGE {
        return features_dag(st, lits);
    }
    fn term(st: &Store, t: TermId, f: &mut [u8; 32]) {
        if let TermNode::App(g, args) = &st.terms[t as usize].node {
            let b = 16 + (*g % 16) as usize;
            f[b] = f[b].saturating_add(1);
            for &a in args.iter() {
                term(st, a, f);
            }
        }
    }
    let mut f = [0u8; 32];
    for &(a, s) in lits {
        let info = &st.atoms[a as usize];
        let b = ((info.pred * 2 + s as u32) % 16) as usize;
        f[b] = f[b].saturating_add(1);
        for &t in info.args.iter() {
            term(st, t, &mut f);
        }
    }
    f
}

/// `features` for a clause large as a tree, which may be a small dag: the
/// symbols of each shared subterm are counted once (`symbol_counts`).
fn features_dag(st: &Store, lits: &[Lit]) -> [u8; 32] {
    let mut counts = FxHashMap::default();
    let mut f = [0u8; 32];
    for &(a, s) in lits {
        let info = &st.atoms[a as usize];
        let b = ((info.pred * 2 + s as u32) % 16) as usize;
        f[b] = f[b].saturating_add(1);
        for &t in info.args.iter() {
            let c = symbol_counts(st, t, &mut counts);
            f[16..].iter_mut().zip(c).for_each(|(x, y)| *x = x.saturating_add(y));
        }
    }
    f
}

/// The function symbols of `t` as a tree, counted by symbol modulo 16 and
/// saturating at 255, with those of each subterm kept in `memo`. A count
/// made of saturated counts is still exact up to 255, since min(255, a +
/// min(255, x) + min(255, y)) = min(255, a + x + y): so the counts are those
/// of the walk of the tree in `features`.
fn symbol_counts(st: &Store, t: TermId, memo: &mut FxHashMap<TermId, [u8; 16]>) -> [u8; 16] {
    let TermNode::App(g, args) = &st.terms[t as usize].node else {
        return [0; 16];
    };
    if let Some(c) = memo.get(&t) {
        return *c;
    }
    let mut c = [0u8; 16];
    c[(*g % 16) as usize] = 1;
    for &a in args.iter() {
        let ca = symbol_counts(st, a, memo);
        c.iter_mut().zip(ca).for_each(|(x, y)| *x = x.saturating_add(y));
    }
    memo.insert(t, c);
    c
}

/// Undo the bindings made since `mark`.
pub fn undo(bind: &mut [Option<TermId>], trail: &mut Vec<u32>, mark: usize) {
    while trail.len() > mark {
        let v = trail.pop().unwrap();
        bind[v as usize] = None;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::under::tests::shared_terms;

    /// `t` with the variable `v` replaced by `sigma[v]`.
    fn subst(st: &mut Store, t: TermId, sigma: &[TermId], memo: &mut FxHashMap<TermId, TermId>) -> TermId {
        if st.is_ground(t) {
            return t;
        }
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let r = match st.terms[t as usize].node.clone() {
            TermNode::Var(v) => sigma[v as usize],
            TermNode::App(f, args) => {
                let args = args.iter().map(|&a| subst(st, a, sigma, memo)).collect();
                st.app(f, args)
            }
        };
        memo.insert(t, r);
        r
    }

    /// On random shared patterns, matching the dag gives the result, the
    /// bindings and the trail of matching the tree: onto an instance, onto
    /// an instance with a variable bound before, as in the instance or
    /// not, and onto another term.
    #[test]
    fn memo_matching_agrees() {
        let mut st = Store::new();
        let terms = shared_terms(&mut st, 0x5851f42d4c957f2d, 300, 4000);
        let mut seed = 0x14057b7ef767814fu64;
        let mut next = move |m: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % m as u64) as usize
        };
        let (mut matched, mut kept, mut failed) = (0, 0, 0);
        for &p in &terms {
            let sigma: Vec<TermId> = (0..4).map(|_| terms[next(terms.len())]).collect();
            let inst = subst(&mut st, p, &sigma, &mut FxHashMap::default());
            let other = terms[next(terms.len())];
            let v = next(4);
            for (t, before) in [(inst, None), (inst, Some(sigma[v])), (inst, Some(other)), (other, None)] {
                let mut bind = vec![None; 4];
                bind[v] = before;
                let (mut bind_tree, mut trail_tree) = (bind.clone(), Vec::new());
                let (mut bind_dag, mut trail_dag, mut done) = (bind, Vec::new(), FxHashSet::default());
                let tree = match_term(&st, p, t, &mut bind_tree, &mut trail_tree);
                let dag = match_dag(&st, p, t, &mut bind_dag, &mut trail_dag, &mut done);
                assert_eq!((tree, bind_tree, &trail_tree), (dag, bind_dag, &trail_dag));
                matched += tree as usize;
                failed += (!tree && !trail_tree.is_empty()) as usize;
                kept += !done.is_empty() as usize;
            }
        }
        assert!(matched >= 300 && failed >= 50 && kept >= 300, "too few cases: {matched} {failed} {kept}");
    }

    /// A pattern of more than 2^40 symbols as a tree, 43 as a dag, matches
    /// at once onto the same dag over other leaves, and fails at once onto
    /// a term that differs deep inside.
    #[test]
    fn huge_patterns_match_at_once() {
        let mut st = Store::new();
        let (g, h, q) = (st.sym("g", 2, false), st.sym("h", 2, false), st.sym("q", 2, true));
        let (a, b) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b) = (st.app(a, vec![]), st.app(b, vec![]));
        let (x, y) = (st.var(0), st.var(1));
        // g(d, d) n times from d
        let nest = |st: &mut Store, d: TermId, n: u32| (0..n).fold(d, |d, _| st.app(g, vec![d, d]));
        let (hxy, hab, hbb) = (st.app(h, vec![x, y]), st.app(h, vec![a, b]), st.app(h, vec![b, b]));
        let pattern = nest(&mut st, hxy, 40);
        assert!(st.terms[pattern as usize].size > LARGE);
        let same = nest(&mut st, hab, 40);
        let (mut bind, mut trail) = (vec![None; 2], Vec::new());
        assert!(match_term(&st, pattern, same, &mut bind, &mut trail));
        assert_eq!((&bind[..], &trail[..]), (&[Some(a), Some(b)][..], &[0, 1][..]));
        // g(i, j): i as `same` one level down, j the same from h(b, b)
        let (i, j) = (nest(&mut st, hab, 39), nest(&mut st, hbb, 39));
        let differs = st.app(g, vec![i, j]);
        let (mut bind, mut trail) = (vec![None; 2], Vec::new());
        assert!(!match_term(&st, pattern, differs, &mut bind, &mut trail));
        assert_eq!(trail, [0, 1]);
        // atoms: each large argument is matched as a dag
        let (qp, qs, qd) = (
            st.atom(q, vec![pattern, pattern]),
            st.atom(q, vec![same, same]),
            st.atom(q, vec![same, differs]),
        );
        let (mut bind, mut trail) = (vec![None; 2], Vec::new());
        assert!(match_atom(&st, qp, qs, &mut bind, &mut trail));
        assert_eq!(trail, [0, 1]);
        let (mut bind, mut trail) = (vec![None; 2], Vec::new());
        assert!(!match_atom(&st, qp, qd, &mut bind, &mut trail));
    }

    /// On random clauses of shared terms, the mask and the features made
    /// on the dags are those made on the trees.
    #[test]
    fn dag_masks_and_features_agree() {
        let mut st = Store::new();
        // symbols past 16 and 32, for the buckets
        for i in 0..20 {
            st.sym(&format!("s{i}"), 0, false);
        }
        let terms = shared_terms(&mut st, 0x2c1b3c6d8a5f7e91, 300, 4000);
        let preds: Vec<_> = (0..20).map(|i| st.sym(&format!("p{i}"), 2, true)).collect();
        let mut seed = 0x7f4a7c159e3779b9u64;
        let mut next = move |m: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % m as u64) as usize
        };
        let mut saturated = 0;
        for _ in 0..300 {
            let lits: Vec<Lit> = (0..1 + next(3))
                .map(|_| {
                    let (x, y) = (terms[next(terms.len())], terms[next(terms.len())]);
                    (st.atom(preds[next(preds.len())], vec![x, y]), next(2) == 0)
                })
                .collect();
            assert!(tree_size(&st, &lits) <= LARGE);
            assert_eq!(clause_mask(&st, &lits), clause_mask_dag(&st, &lits));
            let fv = features(&st, &lits);
            assert_eq!(fv, features_dag(&st, &lits));
            saturated += fv[16..].contains(&255) as usize;
        }
        assert!(saturated >= 50, "too few saturated counts to test: {saturated}");
    }

    /// A clause of more than 2^40 symbols as a tree, 43 as a dag, has its
    /// mask and its features at once.
    #[test]
    fn huge_clauses_are_counted_at_once() {
        let mut st = Store::new();
        let (g, h, p) = (st.sym("g", 2, false), st.sym("h", 2, false), st.sym("p", 1, true));
        let (x, y) = (st.var(0), st.var(1));
        let hxy = st.app(h, vec![x, y]);
        let d = (0..40).fold(hxy, |d, _| st.app(g, vec![d, d]));
        let pd = st.atom(p, vec![d]);
        let lits = [(pd, true)];
        assert!(tree_size(&st, &lits) > LARGE);
        let lit = 1u64 << ((p * 2 + 1) % 32);
        assert_eq!(clause_mask(&st, &lits), lit | 1 << (32 + g % 32) | 1 << (32 + h % 32));
        let mut want = [0u8; 32];
        want[((p * 2 + 1) % 16) as usize] = 1;
        want[16 + (g % 16) as usize] = 255;
        want[16 + (h % 16) as usize] = 255;
        assert_eq!(features(&st, &lits), want);
    }
}
