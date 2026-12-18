//! Terms and atoms under a unifier: their weight, hash and instances.

use crate::clausify::Lit;
use crate::store::{AtomId, Store, SymKind, TermId, TermNode};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};

/// Clauses larger than this as trees are dropped: the arguments of epsilon
/// terms repeat each other, and a small term can be a huge tree, which the
/// indexes walk.
pub const MAX_SIZE: u32 = 50_000;

/// The size as a tree above which a walk visits each shared subterm of a
/// term once (with a set or a memo), instead of walking the tree. A term
/// this large may be a small dag whose subterms repeat each other, as the
/// parameters of nested epsilon terms do, and its tree may be far too
/// large to walk. A smaller term is walked as a tree, as it always was,
/// and so is every term of a clause within `MAX_SIZE`. Both walks give the
/// same results, so a search does not depend on which one runs.
pub const LARGE: u32 = 1 << 16;

const _: () = assert!(LARGE > MAX_SIZE);

/// The size of the literals as trees.
pub fn tree_size(st: &Store, lits: &[Lit]) -> u32 {
    let args = lits.iter().flat_map(|l| st.atoms[l.0 as usize].args.iter());
    args.fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size))
}

/// The variables of `t`, in order of first occurrence, added to `out`.
pub fn vars_of(st: &Store, t: TermId, out: &mut Vec<u32>) {
    if st.terms[t as usize].size > LARGE {
        return vars_of_dag(st, t, out);
    }
    vars_of_tree(st, t, out)
}

fn vars_of_tree(st: &Store, t: TermId, out: &mut Vec<u32>) {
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
                vars_of_tree(st, a, out);
            }
        }
    }
}

/// `vars_of` for a term large as a tree: the same preorder, without
/// recursion, but a subterm met again is skipped, since its variables were
/// all added at its first visit. So the order is the same. The variables
/// listed are also kept in a set.
fn vars_of_dag(st: &Store, t: TermId, out: &mut Vec<u32>) {
    let mut listed: FxHashSet<u32> = out.iter().copied().collect();
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    // the argument lists being visited, each with its next argument
    let mut stack: Vec<(&[TermId], usize)> = vec![(std::slice::from_ref(&t), 0)];
    while let Some((args, i)) = stack.last_mut() {
        let Some(&x) = args.get(*i) else {
            stack.pop();
            continue;
        };
        *i += 1;
        let info = &st.terms[x as usize];
        if info.ground {
            continue;
        }
        match &info.node {
            TermNode::Var(v) => {
                if listed.insert(*v) {
                    out.push(*v);
                }
            }
            TermNode::App(_, xs) => {
                if seen.insert(x) {
                    stack.push((xs, 0));
                }
            }
        }
    }
}

fn mix(h: u64, x: u64) -> u64 {
    (h.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95)
}

/// A structural hash of the ground term `t`, never 0 (memoized by term).
pub fn ground_hash(st: &Store, t: TermId, memo: &mut Vec<u64>) -> u64 {
    if let Some(&h) = memo.get(t as usize)
        && h != 0
    {
        return h;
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

/// The weight of literal `a` of sign `s` (bank `b`) under the unifier (one
/// for the predicate, and the weights of the arguments as the store weighs
/// terms; anything above `limit` may be cut short), and a hash of it up to
/// the names of its variables (numbered in order of occurrence): variants
/// hash alike.
#[allow(clippy::too_many_arguments)]
pub fn canon_under(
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
                (if eps { w.saturating_add(1) } else { w }, h)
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

pub fn unify_atoms(st: &Store, u: &mut Unifier, a: AtomId, ba: u8, b: AtomId, bb: u8) -> bool {
    let (x, y) = (&st.atoms[a as usize], &st.atoms[b as usize]);
    x.pred == y.pred && x.args.iter().zip(y.args.iter()).all(|(&s, &t)| u.unify(st, s, ba, t, bb))
}

/// Atom `x` (bank `b`) under the unifier, its variables renumbered as in
/// `Unifier::resolve`.
pub fn resolve_atom(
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

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::order::SATURATED;

    /// `n` random terms over f/2, g/1, h/3, a, b and the variables 0 to 3,
    /// each made of earlier ones: they share their subterms, and are often
    /// much larger as trees than as dags. None is larger than `max` as a
    /// tree, so that the tree walks they are checked against stay quick.
    pub(crate) fn shared_terms(st: &mut Store, seed: u64, n: usize, max: u32) -> Vec<TermId> {
        let syms = [(st.sym("f", 2, false), 2), (st.sym("g", 1, false), 1), (st.sym("h", 3, false), 3)];
        let (a, b) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let mut pool = vec![st.app(a, vec![]), st.app(b, vec![])];
        pool.extend((0..4).map(|v| st.var(v)));
        let mut seed = seed | 1;
        let mut next = move |m: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % m as u64) as usize
        };
        let mut out = Vec::new();
        while out.len() < n {
            let (f, k) = syms[next(3)];
            let mut args = Vec::new();
            for _ in 0..k {
                // half of the arguments among the last terms made, so that
                // the terms grow
                let i = match next(2) {
                    0 => pool.len() - 1 - next(pool.len().min(8)),
                    _ => next(pool.len()),
                };
                args.push(pool[i]);
            }
            let t = st.app(f, args);
            if st.terms[t as usize].size <= max && !pool.contains(&t) {
                pool.push(t);
                out.push(t);
            }
        }
        out
    }

    /// On random shared terms, the variables listed by the walk of the dag
    /// are those of the walk of the tree, in the same order, after those
    /// already listed.
    #[test]
    fn dag_walks_agree_with_trees() {
        let mut st = Store::new();
        let terms = shared_terms(&mut st, 0x2545f4914f6cdd1d, 300, 4000);
        let shared = terms.iter().filter(|&&t| st.terms[t as usize].size > 100).count();
        assert!(shared >= 100, "too few large terms to test: {shared}");
        let before: [&[u32]; 4] = [&[], &[2], &[3, 0], &[1, 3, 0, 2]];
        for (i, &t) in terms.iter().enumerate() {
            let (mut tree, mut dag) = (before[i % 4].to_vec(), before[i % 4].to_vec());
            vars_of_tree(&st, t, &mut tree);
            vars_of_dag(&st, t, &mut dag);
            assert_eq!(tree, dag, "{}", st.show_term(t));
        }
    }

    /// A term of more than 2^40 symbols as a tree, but 43 as a dag, is
    /// walked at once.
    #[test]
    fn huge_terms_are_walked_once() {
        let mut st = Store::new();
        let (g, h) = (st.sym("g", 2, false), st.sym("h", 2, false));
        let (x, y) = (st.var(0), st.var(1));
        let hxy = st.app(h, vec![x, y]);
        // d = g(d', d') 40 times from h(X, Y)
        let d = (0..40).fold(hxy, |d, _| st.app(g, vec![d, d]));
        assert!(st.terms[d as usize].size > LARGE);
        let mut vars = Vec::new();
        vars_of(&st, d, &mut vars);
        assert_eq!(vars, [0, 1]);
        assert!(st.has_var(d, 0) && st.has_var(d, 1) && !st.has_var(d, 2));
        let mut n = 0;
        st.max_var(d, &mut n);
        assert_eq!(n, 2);
    }

    #[test]
    fn epsilon_weights_saturate_under_a_unifier() {
        let mut st = Store::new();
        let (p, q) = (st.sym("p", 1, true), st.sym("q", 2, true));
        let (a, g) = (st.sym("a", 0, false), st.sym("g", 2, false));
        let a = st.app(a, vec![]);
        // d = g(d', d') 32 times from a: its weight saturates
        let d = (0..32).fold(a, |d, _| st.app(g, vec![d, d]));
        assert_eq!(st.terms[d as usize].weight, SATURATED);
        // p(eps x. q(x, X)) with X bound to d: the epsilon term weighs one
        // over d, which saturates as well
        let (x, y) = (st.var(0), st.var(100));
        let qyx = st.atom(q, vec![y, x]);
        let body = st.f_atom(qyx);
        let e = st.epsilon(100, body, true);
        let pe = st.atom(p, vec![e]);
        let mut u = Unifier::new(1, 0);
        assert!(u.unify(&st, x, 0, d, 1));
        let (w, _) = canon_under(&st, &u, pe, true, 0, u32::MAX, &mut Vec::new(), &mut Vec::new());
        assert_eq!(w, SATURATED);
    }
}
