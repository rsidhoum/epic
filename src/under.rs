//! Terms and atoms under a unifier: their weight, hash and instances.

use crate::clausify::Lit;
use crate::store::{AtomId, Store, SymKind, TermId, TermNode};
use crate::unify::Unifier;
use rustc_hash::FxHashMap;

/// Clauses larger than this as trees are dropped: the arguments of epsilon
/// terms repeat each other, and a small term can be a huge tree, which the
/// indexes walk.
pub const MAX_SIZE: u32 = 50_000;

/// The size of the literals as trees.
pub fn tree_size(st: &Store, lits: &[Lit]) -> u32 {
    let args = lits.iter().flat_map(|l| st.atoms[l.0 as usize].args.iter());
    args.fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size))
}

/// The variables of `t`, in order of first occurrence, added to `out`.
pub fn vars_of(st: &Store, t: TermId, out: &mut Vec<u32>) {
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
mod tests {
    use super::*;
    use crate::order::SATURATED;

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
