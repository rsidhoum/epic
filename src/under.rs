//! Terms and atoms under a unifier: their weight, hash and instances.

use crate::clausify::Lit;
use crate::store::{AtomId, Store, SymKind, TermId, TermNode};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};

/// Clauses larger than this as trees are dropped: the arguments of epsilon
/// terms repeat each other, and a small term can be a huge tree, which the
/// indexes walk. With the bound on the dag (`too_large`), only if they also
/// have more distinct subterms than this, or too many argument places.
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

/// The size as a tree above which an index of the searches on this store
/// keeps a stored argument list beside its tree, not flattened in it:
/// `LARGE` if the input has epsilon terms of its own
/// (`Store::per_occurrence`), whose clauses may be small dags that are
/// huge trees; otherwise never, so that the indexes are the ones they
/// always were. The discrimination trees of eres and unit are to be built
/// with it.
pub fn index_large(st: &Store) -> u32 {
    if st.per_occurrence { LARGE } else { u32::MAX }
}

/// The most distinct subterms and argument places together of a clause
/// larger than `MAX_SIZE` as a tree that a search with the bound on the
/// dag keeps (`too_large`). With its distinct subterms at most `MAX_SIZE`,
/// this bounds what one clause adds to the store (about 35 MB) and what a
/// walk of each shared subterm once costs on it. An epsilon term of a
/// block of four or five quantifiers can have millions of parameters:
/// input clauses of 6 to 15 distinct subterms with up to 8.2 million
/// places were seen, which a bound of 2^20 left out.
pub const MAX_SHARED: u32 = 1 << 23;

/// Does a search on this store bound its clauses as dags (`too_large`)?
/// Only in a first-order problem with epsilon terms of its own
/// (`Store::per_occurrence`): there the parameters of the epsilon terms of
/// a block of quantifiers repeat each other at each occurrence, and a
/// clause of a few dozen distinct subterms can have millions of symbols
/// as a tree. Elsewhere the bound is on the tree, as it always was;
/// higher-order problems keep it too.
pub fn dag_bound(st: &Store, first_order: bool) -> bool {
    st.per_occurrence && first_order
}

/// Is the clause `lits` too large for a search? Larger than `MAX_SIZE` as
/// a tree; with `dag` (`dag_bound`), also as a dag: more than `MAX_SIZE`
/// distinct subterms, or more than `MAX_SHARED` distinct subterms and
/// argument places together (`shared_size`). A clause within `MAX_SIZE`
/// as a tree is never too large, whatever `dag` says.
pub fn too_large(st: &Store, lits: &[Lit], dag: bool) -> bool {
    tree_size(st, lits) > MAX_SIZE
        && (!dag || {
            let (nodes, places) = shared_size(st, lits, MAX_SIZE, MAX_SHARED);
            nodes > MAX_SIZE || nodes.saturating_add(places) > MAX_SHARED
        })
}

/// The size of the clause `lits` as a dag: its distinct subterms (ground
/// ones and variables included), and the argument places of those
/// subterms and of its literals. The count stops once the subterms are
/// more than `max_nodes`, or both together more than `max_total`: it then
/// gives what it counted so far, which is over the bound. Each subterm is
/// visited once, without recursion, so the cost is at most `max_total`
/// steps whatever the size of the tree.
pub fn shared_size(st: &Store, lits: &[Lit], max_nodes: u32, max_total: u32) -> (u32, u32) {
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = Vec::new();
    let (mut nodes, mut places) = (0u32, 0u32);
    let over = |nodes: u32, places: u32| nodes > max_nodes || nodes.saturating_add(places) > max_total;
    for &(a, _) in lits {
        let args = &st.atoms[a as usize].args;
        places = places.saturating_add(args.len() as u32);
        if over(nodes, places) {
            return (nodes, places);
        }
        stack.extend(args.iter().copied());
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            nodes += 1;
            if let TermNode::App(_, xs) = &st.terms[t as usize].node {
                places = places.saturating_add(xs.len() as u32);
                if !over(nodes, places) {
                    stack.extend(xs.iter().copied());
                }
            }
            if over(nodes, places) {
                return (nodes, places);
            }
        }
    }
    (nodes, places)
}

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

/// The steps after which a walk under a unifier (`canon_under`, and the
/// weights of `crate::weights::Weigher`) is given up, to walk each shared
/// subterm once instead.
#[cfg(not(test))]
pub(crate) fn walk_above() -> u32 {
    LARGE
}

/// In the tests, `LARGE` unless a test sets another.
#[cfg(test)]
pub(crate) fn walk_above() -> u32 {
    tests::WALK_ABOVE.get()
}

/// The steps after which a walk under a unifier is given up in a problem
/// with epsilon terms of its own (`Store::per_occurrence`). There the
/// instances of literals are often huge trees of a few distinct subterms,
/// and a step of `unit` may weigh and hash tens of thousands of them: a
/// tree walk of `LARGE` steps before each walk of the dag would cost far
/// more than the walk of the dag.
pub const EPS_WALK: u32 = 256;

/// The step a walk under a unifier starts from: 0, or with epsilon terms
/// of the problem's own `EPS_WALK` steps before `walk_above()`, so that it
/// is given up after `EPS_WALK` steps. Both walks give the same, so this
/// changes the speed only.
pub(crate) fn first_step(st: &Store) -> u32 {
    if st.per_occurrence { walk_above().saturating_sub(EPS_WALK) } else { 0 }
}

/// The weight of literal `a` of sign `s` (bank `b`) under the unifier (one
/// for the predicate, and the weights of the arguments as the store weighs
/// terms; anything above `limit` may be cut short), and a hash of it up to
/// the names of its variables (numbered in order of occurrence): variants
/// hash alike. The literal is walked as a tree; if that takes more than
/// `LARGE` steps (`EPS_WALK` with epsilon terms of the problem's own,
/// `first_step`), it is walked again by `canon_shared`, which gives the
/// same.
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
    #[allow(clippy::too_many_arguments)]
    fn term(
        st: &Store,
        u: &Unifier,
        t: TermId,
        b: u8,
        limit: u32,
        memo: &mut Vec<u64>,
        vars: &mut Vec<(u32, u8)>,
        steps: &mut u32,
    ) -> (u32, u64) {
        // past `LARGE` steps, the walk is given up
        *steps += 1;
        if *steps > walk_above() {
            return (0, 0);
        }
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
                    let (wx, hx) = term(st, u, x, b, limit, memo, vars, steps);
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
    let mut steps = first_step(st);
    let mut h = mix(7, (st.atoms[a as usize].pred as u64) << 1 | s as u64);
    let mut w = 1u32;
    for &t in st.atoms[a as usize].args.iter() {
        let (wt, ht) = term(st, u, t, b, limit, memo, vars, &mut steps);
        h = mix(h, ht);
        w = w.saturating_add(wt);
        if w > limit {
            break;
        }
    }
    if steps > walk_above() {
        return canon_shared(st, u, a, s, b, limit, memo, vars);
    }
    (w, h)
}

/// `canon_under`, walking each (term, bank) under the unifier once: the
/// instance of a literal may be a small dag but a huge tree. A subterm met
/// again had its variables numbered at its first visit, so its weight and
/// hash are those of that visit, which are kept. Where its weight went
/// past `limit` and the walk of its arguments stopped, that walk stops at
/// the same place again, as weights do not depend on the numbering.
#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn canon_shared(
    st: &Store,
    u: &Unifier,
    a: AtomId,
    s: bool,
    b: u8,
    limit: u32,
    memo: &mut Vec<u64>,
    vars: &mut Vec<(u32, u8)>,
) -> (u32, u64) {
    #[allow(clippy::too_many_arguments)]
    fn term(
        st: &Store,
        u: &Unifier,
        t: TermId,
        b: u8,
        limit: u32,
        memo: &mut Vec<u64>,
        vars: &mut Vec<(u32, u8)>,
        done: &mut FxHashMap<(TermId, u8), (u32, u64)>,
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
                if let Some(&r) = done.get(&(t, b)) {
                    return r;
                }
                let eps = matches!(st.syms[*f as usize].kind, SymKind::Eps(_));
                let mut h = mix(3, *f as u64);
                let mut w = if eps { 0u32 } else { 1u32 };
                for &x in args.iter() {
                    let (wx, hx) = term(st, u, x, b, limit, memo, vars, done);
                    h = mix(h, hx);
                    w = if eps { w.max(wx) } else { w.saturating_add(wx) };
                    if !eps && w > limit {
                        break;
                    }
                }
                let r = (if eps { w.saturating_add(1) } else { w }, h);
                done.insert((t, b), r);
                r
            }
        }
    }
    vars.clear();
    let mut done = FxHashMap::default();
    let mut h = mix(7, (st.atoms[a as usize].pred as u64) << 1 | s as u64);
    let mut w = 1u32;
    for &t in st.atoms[a as usize].args.iter() {
        let (wt, ht) = term(st, u, t, b, limit, memo, vars, &mut done);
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
    use std::cell::Cell;

    thread_local! {
        /// The steps after which a walk under a unifier is given up.
        pub(crate) static WALK_ABOVE: Cell<u32> = const { Cell::new(LARGE) };
    }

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

    /// On random literals under random unifiers and limits, the walk of
    /// each (term, bank) once gives the weight, the hash and the variables
    /// of the walk of the tree.
    #[test]
    fn shared_walks_under_a_unifier_agree_with_trees() {
        use crate::unify::tests::{next, pool};
        let mut st = Store::new();
        let pool = pool(&mut st, 0x853c49e6748fea9b, 2000);
        let p = st.sym("p", 2, true);
        let mut seed = 0x9e3779b97f4a7c15;
        let (mut ghash, mut u, mut trees) = (Vec::new(), Unifier::new(4, 4), 0);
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
            let a = st.atom(p, args);
            let (s, b) = (case % 2 == 0, next(&mut seed, 2) as u8);
            let limit = [u32::MAX, 64, 16, 1000][case % 4];
            let (mut tv, mut sv) = (Vec::new(), Vec::new());
            let tree = canon_under(&st, &u, a, s, b, limit, &mut ghash, &mut tv);
            let shared = canon_shared(&st, &u, a, s, b, limit, &mut ghash, &mut sv);
            assert_eq!((tree, &tv), (shared, &sv), "{case}");
            // the instance is small enough to be walked as a tree
            let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
            let x = resolve_atom(&mut st, &u, a, b, &mut names, &mut memo);
            trees += (tree_size(&st, &[(x, s)]) < LARGE) as u32;
        }
        assert!(trees >= 500, "too few instances walked as trees: {trees}");
    }

    /// Walks given up after a few steps, as they are after `LARGE` steps
    /// out of the tests, then walked again by `canon_shared`, give the
    /// weight, the hash and the variables of the walk of the tree that is
    /// never given up: on random literals under random unifiers and limits,
    /// given up at the first step or later, or after `EPS_WALK` steps in a
    /// problem with epsilon terms of its own.
    #[test]
    fn walks_given_up_agree_with_trees() {
        use crate::unify::tests::{next, pool};
        let mut st = Store::new();
        let pool = pool(&mut st, 0x853c49e6748fea9b, 2000);
        let p = st.sym("p", 2, true);
        let mut seed = 0x2545f4914f6cdd1d;
        let (mut ghash, mut u) = (Vec::new(), Unifier::new(4, 4));
        let (mut numbered, mut cut, mut long) = (0, 0, 0);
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
            let a = st.atom(p, args);
            let (s, b) = (case % 2 == 0, next(&mut seed, 2) as u8);
            let limit = [u32::MAX, 64, 16, 1000][case % 4];
            let (mut tv, mut gv) = (Vec::new(), Vec::new());
            WALK_ABOVE.set(u32::MAX);
            let tree = canon_under(&st, &u, a, s, b, limit, &mut ghash, &mut tv);
            WALK_ABOVE.set([0, 3, 30, 300][next(&mut seed, 4)]);
            let given_up = canon_under(&st, &u, a, s, b, limit, &mut ghash, &mut gv);
            WALK_ABOVE.set(LARGE);
            assert_eq!((tree, &tv), (given_up, &gv), "{case}");
            st.per_occurrence = true;
            let mut ev = Vec::new();
            let eps = canon_under(&st, &u, a, s, b, limit, &mut ghash, &mut ev);
            st.per_occurrence = false;
            assert_eq!((tree, &tv), (eps, &ev), "{case}");
            numbered += (tv.len() >= 2) as u32;
            cut += (tree.0 > limit) as u32;
            // an instance of more than `EPS_WALK` symbols: its walk is given up
            let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
            let x = resolve_atom(&mut st, &u, a, b, &mut names, &mut memo);
            long += (limit == u32::MAX && tree_size(&st, &[(x, s)]) > EPS_WALK) as u32;
        }
        assert!(
            numbered >= 200 && cut >= 100 && long >= 50,
            "{numbered} with variables, {cut} cut, {long} long"
        );
    }

    /// A literal whose instance is a tree of more than 2^40 symbols, but a
    /// small dag, is weighed and hashed at once.
    #[test]
    fn huge_instances_are_walked_once() {
        let mut st = Store::new();
        let (p, g, h) = (st.sym("p", 1, true), st.sym("g", 2, false), st.sym("h", 2, false));
        let e = crate::unify::tests::eps_symbol(&mut st, 16);
        let (x, y, z) = (st.var(0), st.var(1), st.var(2));
        let hyz = st.app(h, vec![y, z]);
        // d = g(d', d') 40 times from h(Y, Z), and ten epsilon terms of
        // arity 16 nested over Y: it weighs 11
        let d = (0..40).fold(hyz, |d, _| st.app(g, vec![d, d]));
        let n = (0..10).fold(y, |n, _| st.app(e, vec![n; 16]));
        let px = st.atom(p, vec![x]);
        for (t, w) in [(d, u32::MAX), (n, 12)] {
            assert_eq!(st.terms[t as usize].size, u32::MAX);
            let mut u = Unifier::new(1, 3);
            assert!(u.unify(&st, x, 0, t, 1));
            let mut vars = Vec::new();
            let (wt, _) = canon_under(&st, &u, px, true, 0, u32::MAX, &mut Vec::new(), &mut vars);
            assert_eq!(wt, w);
            assert_eq!(vars, if t == d { vec![(1, 1), (2, 1)] } else { vec![(1, 1)] });
            // cut short: no walk of the tree either
            let (wt, _) = canon_under(&st, &u, px, true, 0, 64, &mut Vec::new(), &mut vars);
            assert!(if t == d { wt > 64 } else { wt == 12 });
        }
    }

    /// The size of a clause as a dag: its distinct subterms, and the
    /// argument places of those and of its literals; the count stops past
    /// its bounds.
    #[test]
    fn shared_sizes_count_subterms_and_places() {
        let mut st = Store::new();
        let (p, q) = (st.sym("p", 1, true), st.sym("q", 2, true));
        let (f, a) = (st.sym("f", 2, false), st.sym("a", 0, false));
        let a = st.app(a, vec![]);
        let faa = st.app(f, vec![a, a]);
        // f(a, a) and a; one place in p, two in f
        let pf = st.atom(p, vec![faa]);
        assert_eq!(shared_size(&st, &[(pf, true)], MAX_SIZE, MAX_SHARED), (2, 3));
        // q(X, f(a, a)) with p(f(a, a)): X is a subterm, f(a, a) counts once
        let x = st.var(0);
        let qx = st.atom(q, vec![x, faa]);
        assert_eq!(shared_size(&st, &[(pf, true), (qx, false)], MAX_SIZE, MAX_SHARED), (3, 5));
        // an epsilon term of c10a's arity, whose parameters are all a
        let e = st.sym("e", 353_640, false);
        let big = st.app(e, vec![a; 353_640]);
        let pe = st.atom(p, vec![big]);
        assert_eq!(tree_size(&st, &[(pe, true)]), 353_641);
        assert_eq!(shared_size(&st, &[(pe, true)], MAX_SIZE, MAX_SHARED), (2, 353_641));
        // stopped once past the bound, before the parameters are visited
        assert_eq!(shared_size(&st, &[(pe, true)], MAX_SIZE, 1000), (1, 353_641));
        assert_eq!(shared_size(&st, &[(pf, true), (qx, false)], 2, MAX_SHARED), (3, 5));
    }

    /// The size bound: on the tree, or with `dag` (a first-order problem
    /// with epsilon terms of its own) on the tree and the dag; each of the
    /// tree, the distinct subterms and the places over and under its bound.
    #[test]
    fn too_large_is_on_the_tree_or_on_the_dag() {
        let mut st = Store::new();
        let p = st.sym("p", 1, true);
        let (g, s, a) = (st.sym("g", 2, false), st.sym("s", 1, false), st.sym("a", 0, false));
        let a = st.app(a, vec![]);
        let lit = |st: &mut Store, t: TermId| vec![(st.atom(p, vec![t]), true)];
        // small: g(a, a)
        let gaa = st.app(g, vec![a, a]);
        let small = lit(&mut st, gaa);
        // a large tree, a small dag: g(d, d) 40 times from a
        let d = (0..40).fold(a, |d, _| st.app(g, vec![d, d]));
        let shared = lit(&mut st, d);
        // more than MAX_SIZE distinct subterms: s(..s(a)..) 60000 times
        let chain = (0..60_000).fold(a, |t, _| st.app(s, vec![t]));
        let deep = lit(&mut st, chain);
        // two subterms, but MAX_SHARED places and subterms together, or one more
        let wide = |st: &mut Store, n: u32| {
            let k = st.sym(&format!("k{n}"), n, false);
            let t = st.app(k, vec![a; n as usize]);
            lit(st, t)
        };
        let (fits, over) = (wide(&mut st, MAX_SHARED - 3), wide(&mut st, MAX_SHARED - 2));
        assert_eq!(shared_size(&st, &fits, MAX_SIZE, MAX_SHARED), (2, MAX_SHARED - 2));
        assert_eq!(shared_size(&st, &deep, u32::MAX, u32::MAX), (60_001, 60_001));
        // (clause, too large on the tree, too large on the dag)
        let cases = [
            (&small, false, false),
            (&shared, true, false),
            (&deep, true, true),
            (&fits, true, false),
            (&over, true, true),
        ];
        for (case, (lits, tree, dag)) in cases.into_iter().enumerate() {
            assert_eq!(too_large(&st, lits, false), tree, "{case} on the tree");
            assert_eq!(too_large(&st, lits, true), dag, "{case} on the dag");
            // the bound of a search
            for (per_occurrence, first_order) in [(false, true), (false, false), (true, false), (true, true)]
            {
                st.per_occurrence = per_occurrence;
                let on_dag = dag_bound(&st, first_order);
                assert_eq!(on_dag, per_occurrence && first_order);
                assert_eq!(too_large(&st, lits, on_dag), if on_dag { dag } else { tree }, "{case}");
            }
        }
    }

    /// On random clauses of shared terms, `shared_size` gives the distinct
    /// subterms and places of an independent count (a recursive walk of
    /// the tree, or of the dag for terms too large to walk as trees); under
    /// random caps it says over exactly when the count is, and is exact
    /// otherwise; and `too_large` follows the count.
    #[test]
    fn shared_sizes_agree_with_counts_on_random_clauses() {
        use crate::unify::tests::next;
        fn count(st: &Store, t: TermId, as_tree: bool, seen: &mut FxHashSet<TermId>) {
            if !seen.insert(t) && !as_tree {
                return;
            }
            if let TermNode::App(_, xs) = &st.terms[t as usize].node {
                xs.iter().for_each(|&x| count(st, x, as_tree, seen));
            }
        }
        let mut st = Store::new();
        let preds = [st.sym("p", 1, true), st.sym("q", 2, true), st.sym("r", 3, true)];
        let mut seed = 0x9e3779b97f4a7c15;
        let (mut over, mut exact, mut kept) = (0, 0, 0);
        for (round, max) in [(0, 4000), (1, 1 << 30)] {
            let pool = shared_terms(&mut st, 0x1234 + round, 300, max);
            for case in 0..1000 {
                let mut lits = Vec::new();
                for _ in 0..1 + next(&mut seed, 3) {
                    let k = next(&mut seed, 3);
                    let args = (0..=k).map(|_| pool[next(&mut seed, pool.len())]).collect();
                    lits.push((st.atom(preds[k], args), next(&mut seed, 2) == 0));
                }
                let mut seen = FxHashSet::default();
                let mut places = 0u64;
                for &(a, _) in &lits {
                    let args = &st.atoms[a as usize].args;
                    places += args.len() as u64;
                    args.iter().for_each(|&t| count(&st, t, round == 0, &mut seen));
                }
                for &t in &seen {
                    if let TermNode::App(_, xs) = &st.terms[t as usize].node {
                        places += xs.len() as u64;
                    }
                }
                let nodes = seen.len() as u64;
                let all = shared_size(&st, &lits, u32::MAX, u32::MAX);
                assert_eq!((all.0 as u64, all.1 as u64), (nodes, places), "{round} {case}");
                // caps up to twice the counts: over or not, about half the time each
                let (mn, mt) = (
                    1 + next(&mut seed, 2 * nodes as usize),
                    1 + next(&mut seed, 2 * (nodes + places) as usize),
                );
                let (n, p) = shared_size(&st, &lits, mn as u32, mt as u32);
                if nodes > mn as u64 || nodes + places > mt as u64 {
                    assert!(n as usize > mn || (n + p) as usize > mt, "{round} {case}: {n} {p}");
                    assert!(n as u64 <= nodes && p as u64 <= places, "{round} {case}");
                    over += 1;
                } else {
                    assert_eq!((n as u64, p as u64), (nodes, places), "{round} {case}");
                    exact += 1;
                }
                let tree = tree_size(&st, &lits) > MAX_SIZE;
                let dag = tree && (nodes > MAX_SIZE as u64 || nodes + places > MAX_SHARED as u64);
                assert_eq!(
                    (too_large(&st, &lits, false), too_large(&st, &lits, true)),
                    (tree, dag),
                    "{round} {case}"
                );
                kept += (tree && !dag) as u32;
            }
        }
        assert!(over >= 100 && exact >= 100 && kept >= 100, "{over} over, {exact} exact, {kept} kept");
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
