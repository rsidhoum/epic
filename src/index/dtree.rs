//! Discrimination tree for retrieving generalizations: the stored argument
//! lists that may match onto a query; and instances, those onto which the
//! query may match. Terms are flattened in preorder and every variable is
//! the same key `*`, so a candidate is exact except for repeated variables,
//! which the caller checks by matching.
//!
//! Paths are compressed: the keys below a node down to its next branching
//! point are kept in the node (`tail`), not as a chain of nodes with one
//! child each. The stored lists of one tree have the same number of terms,
//! so none is a prefix of another, and items sit at branching points.
//!
//! A tree made `with_large` keeps the stored lists larger than a bound as
//! trees beside it, not flattened: with the parameters of nested epsilon
//! terms, a small dag can be a tree far too large to write out. Such a list
//! is a candidate of every query whose argument roots it may fit, after the
//! candidates of the tree.

use crate::store::{Store, TermId, TermNode};

const STAR: u32 = u32::MAX;
const NONE: u32 = u32::MAX;

/// The largest query, as a tree, that `generalizations` and `instances`
/// flatten. A larger one may be a small term whose subterms repeat each
/// other (the parameters of nested epsilon terms do), with a flattening far
/// too long to write: it is read as the retrieval goes (`retrieve_reading`,
/// `instances_reading`).
const FLATTEN_AT_MOST: u32 = crate::under::LARGE;

struct Node {
    /// The keys after the edge into this node, before its children.
    tail: Vec<u32>,
    /// The child for a variable, or `NONE`.
    star: u32,
    /// Children for function symbols, sorted by symbol: (symbol, child).
    kids: Vec<(u32, u32)>,
    items: Vec<u32>,
}

impl Node {
    fn new() -> Self {
        Node { tail: Vec::new(), star: NONE, kids: Vec::new(), items: Vec::new() }
    }

    /// The child for `key` at the branching point, or `NONE`.
    fn child(&self, key: u32) -> u32 {
        if key == STAR {
            self.star
        } else {
            self.kids.binary_search_by_key(&key, |&(f, _)| f).map_or(NONE, |i| self.kids[i].1)
        }
    }

    fn add_child(&mut self, key: u32, c: u32) {
        if key == STAR {
            self.star = c;
        } else {
            let i = self.kids.binary_search_by_key(&key, |&(f, _)| f).unwrap_err();
            self.kids.insert(i, (key, c));
        }
    }
}

pub struct DTree {
    nodes: Vec<Node>,
    flat: Vec<u32>,
    skip: Vec<u32>,
    /// Positions to visit: node, offset into its tail, query position.
    stack: Vec<(u32, u32, u32)>,
    /// The size as a tree above which a stored list goes to `side`.
    large: u32,
    /// The stored lists larger than `large`, with their items, in the order
    /// of insertion.
    side: Vec<(Box<[TermId]>, u32)>,
}

/// The size of an argument list as a tree (saturating).
fn list_size(st: &Store, args: &[TermId]) -> u32 {
    args.iter().fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size))
}

/// The key of the root of `t`: its symbol, or `STAR` for a variable.
fn key(st: &Store, t: TermId) -> u32 {
    match &st.terms[t as usize].node {
        TermNode::App(f, _) => *f,
        TermNode::Var(_) => STAR,
    }
}

/// A position in a query that is read, not flattened. The subterms still
/// to read are, from the last frame to the first, the arguments of each
/// frame's list from its next index on. No frame is done: the next subterm
/// is the last frame's, and the query is read when there is no frame left.
/// A copy costs the depth of the position, not the number of subterms
/// still to read, which a symbol of a huge arity makes large.
#[derive(Clone)]
struct Reading<'a> {
    frames: Vec<(&'a [TermId], u32)>,
}

impl<'a> Reading<'a> {
    fn new(args: &'a [TermId]) -> Self {
        Reading { frames: if args.is_empty() { Vec::new() } else { vec![(args, 0)] } }
    }

    /// The next subterm to read, if any.
    fn next(&self) -> Option<TermId> {
        self.frames.last().map(|&(xs, i)| xs[i as usize])
    }

    /// Past the next subterm, without reading it.
    fn skip(&mut self) {
        if let Some((xs, i)) = self.frames.last_mut() {
            *i += 1;
            if *i as usize == xs.len() {
                self.frames.pop();
            }
        }
    }

    /// Past the symbol of the next subterm, into its arguments.
    fn enter(&mut self, st: &'a Store) {
        let Some(t) = self.next() else { return };
        self.skip();
        if let TermNode::App(_, xs) = &st.terms[t as usize].node
            && !xs.is_empty()
        {
            self.frames.push((&xs[..], 0));
        }
    }
}

fn walk(st: &Store, t: TermId, flat: &mut Vec<u32>, skip: &mut Vec<u32>) {
    let i = flat.len();
    flat.push(STAR);
    skip.push(0);
    if let TermNode::App(f, xs) = &st.terms[t as usize].node {
        flat[i] = *f;
        for &x in xs.iter() {
            walk(st, x, flat, skip);
        }
    }
    skip[i] = flat.len() as u32;
}

impl DTree {
    pub fn new() -> Self {
        DTree::with_large(u32::MAX)
    }

    /// A tree that keeps the stored lists larger than `large` as trees
    /// beside it; `new()` keeps every list in the tree.
    pub fn with_large(large: u32) -> Self {
        DTree {
            nodes: vec![Node::new()],
            flat: Vec::new(),
            skip: Vec::new(),
            stack: Vec::new(),
            large,
            side: Vec::new(),
        }
    }

    fn flatten(&mut self, st: &Store, args: &[TermId]) {
        self.flat.clear();
        self.skip.clear();
        for &a in args {
            walk(st, a, &mut self.flat, &mut self.skip);
        }
    }

    pub fn insert(&mut self, st: &Store, args: &[TermId], item: u32) {
        if list_size(st, args) > self.large {
            self.side.push((args.into(), item));
            return;
        }
        self.flatten(st, args);
        let keys = &self.flat;
        let (mut n, mut i) = (0usize, 0usize);
        loop {
            let tail = &self.nodes[n].tail;
            let mut o = 0;
            while o < tail.len() && i < keys.len() && tail[o] == keys[i] {
                o += 1;
                i += 1;
            }
            if o < self.nodes[n].tail.len() {
                // split: the rest of the tail, the children and the items
                // go to a new node below its first key
                let m = self.nodes.len() as u32;
                let node = &mut self.nodes[n];
                let rest = node.tail.split_off(o + 1);
                let key = node.tail.pop().unwrap();
                let moved = Node {
                    tail: rest,
                    star: std::mem::replace(&mut node.star, NONE),
                    kids: std::mem::take(&mut node.kids),
                    items: std::mem::take(&mut node.items),
                };
                node.add_child(key, m);
                self.nodes.push(moved);
            }
            if i == keys.len() {
                self.nodes[n].items.push(item);
                return;
            }
            let c = self.nodes[n].child(keys[i]);
            if c != NONE {
                n = c as usize;
                i += 1;
            } else {
                let c = self.nodes.len() as u32;
                let mut leaf = Node::new();
                leaf.tail = keys[i + 1..].to_vec();
                leaf.items.push(item);
                self.nodes.push(leaf);
                let key = keys[i];
                self.nodes[n].add_child(key, c);
                return;
            }
        }
    }

    /// The items stored under argument lists that may be more general than
    /// `args` (each one at most once): those of the tree, then those beside
    /// it.
    pub fn generalizations(&mut self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        if list_size(st, args) > FLATTEN_AT_MOST {
            self.retrieve_reading(st, args, out);
        } else {
            self.flatten(st, args);
            self.retrieve(out);
        }
        if !self.side.is_empty() {
            self.side_candidates(st, args, false, out);
        }
    }

    /// The items stored under argument lists that may be instances of
    /// `args` (each one at most once): those of the tree, then those beside
    /// it. Where the query has a variable, a whole stored term is skipped:
    /// `left` counts the terms still to skip, by the arities of the symbols
    /// met.
    pub fn instances(&mut self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        if list_size(st, args) > FLATTEN_AT_MOST {
            self.instances_reading(st, args, out);
        } else {
            self.flatten(st, args);
            self.retrieve_instances(st, out);
        }
        if !self.side.is_empty() {
            self.side_candidates(st, args, true, out);
        }
    }

    /// The items of the lists beside the tree whose argument roots may fit
    /// those of the query `args`, in the order of insertion: the same symbol
    /// or a variable, of the stored list for generalizations, of the query
    /// for `instances`. As with the tree's candidates, the caller matches.
    fn side_candidates(&self, st: &Store, args: &[TermId], instances: bool, out: &mut Vec<u32>) {
        for (stored, item) in &self.side {
            let fits = stored.iter().zip(args).all(|(&s, &q)| {
                let (ks, kq) = (key(st, s), key(st, q));
                ks == kq || (if instances { kq } else { ks }) == STAR
            });
            if fits {
                out.push(*item);
            }
        }
    }

    /// The instances of the flattened query.
    fn retrieve_instances(&self, st: &Store, out: &mut Vec<u32>) {
        let arity = |key: u32| if key == STAR { 0 } else { st.syms[key as usize].arity };
        // node, offset into its tail, query position, terms left to skip
        let mut stack: Vec<(u32, u32, u32, u32)> = vec![(0, 0, 0, 0)];
        let len = self.flat.len() as u32;
        // the next position after stored key `key` at query position `i`
        let step = |key: u32, i: u32, left: u32| -> Option<(u32, u32)> {
            if left > 0 {
                Some((i, left - 1 + arity(key)))
            } else if i == len {
                None
            } else if self.flat[i as usize] == STAR {
                Some((i + 1, arity(key)))
            } else {
                (self.flat[i as usize] == key).then_some((i + 1, 0))
            }
        };
        while let Some((n, o, i, left)) = stack.pop() {
            let node = &self.nodes[n as usize];
            if (o as usize) < node.tail.len() {
                if let Some((i, left)) = step(node.tail[o as usize], i, left) {
                    stack.push((n, o + 1, i, left));
                }
                continue;
            }
            if i == len && left == 0 {
                out.extend_from_slice(&node.items);
                continue;
            }
            if node.star != NONE
                && let Some((i, left)) = step(STAR, i, left)
            {
                stack.push((node.star, 0, i, left));
            }
            if left == 0 && self.flat[i as usize] != STAR {
                // one symbol only
                let key = self.flat[i as usize];
                let c = node.child(key);
                if c != NONE {
                    stack.push((c, 0, i + 1, 0));
                }
            } else {
                for &(key, c) in &node.kids {
                    if let Some((i, left)) = step(key, i, left) {
                        stack.push((c, 0, i, left));
                    }
                }
            }
        }
    }

    fn retrieve(&mut self, out: &mut Vec<u32>) {
        self.stack.clear();
        self.stack.push((0, 0, 0));
        let len = self.flat.len() as u32;
        while let Some((n, o, i)) = self.stack.pop() {
            let node = &self.nodes[n as usize];
            if (o as usize) < node.tail.len() {
                if i == len {
                    continue;
                }
                let key = node.tail[o as usize];
                if key == STAR {
                    self.stack.push((n, o + 1, self.skip[i as usize]));
                } else if self.flat[i as usize] == key {
                    self.stack.push((n, o + 1, i + 1));
                }
                continue;
            }
            if i == len {
                out.extend_from_slice(&node.items);
                continue;
            }
            if node.star != NONE {
                self.stack.push((node.star, 0, self.skip[i as usize]));
            }
            let q = self.flat[i as usize];
            if q != STAR {
                let c = node.child(q);
                if c != NONE {
                    self.stack.push((c, 0, i + 1));
                }
            }
        }
    }

    /// `retrieve` for the query `args` not flattened, read as a `Reading`,
    /// so that the parts that a variable of the tree skips are never read.
    /// The candidates are those of `retrieve`, in the same order.
    fn retrieve_reading(&self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        let mut stack: Vec<(u32, u32, Reading)> = vec![(0, 0, Reading::new(args))];
        while let Some((n, o, mut q)) = stack.pop() {
            let node = &self.nodes[n as usize];
            if (o as usize) < node.tail.len() {
                let Some(t) = q.next() else { continue };
                let k = node.tail[o as usize];
                if k == STAR {
                    q.skip();
                } else if key(st, t) == k {
                    q.enter(st);
                } else {
                    continue;
                }
                stack.push((n, o + 1, q));
                continue;
            }
            let Some(t) = q.next() else {
                out.extend_from_slice(&node.items);
                continue;
            };
            if node.star != NONE {
                let mut past = q.clone();
                past.skip();
                stack.push((node.star, 0, past));
            }
            let k = key(st, t);
            if k != STAR {
                let c = node.child(k);
                if c != NONE {
                    q.enter(st);
                    stack.push((c, 0, q));
                }
            }
        }
    }

    /// `instances` for the query `args` not flattened, read as a `Reading`:
    /// a variable of the query passes one subterm of the reading, and
    /// `left` counts the stored terms that it covers. The candidates are
    /// those of `instances`, in the same order.
    fn instances_reading(&self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        let arity = |key: u32| if key == STAR { 0 } else { st.syms[key as usize].arity };
        // node, offset into its tail, query position, terms left to skip
        let mut stack: Vec<(u32, u32, Reading, u32)> = vec![(0, 0, Reading::new(args), 0)];
        while let Some((n, o, mut q, left)) = stack.pop() {
            let node = &self.nodes[n as usize];
            if (o as usize) < node.tail.len() {
                let k = node.tail[o as usize];
                let left = if left > 0 {
                    left - 1 + arity(k)
                } else {
                    let Some(t) = q.next() else { continue };
                    match key(st, t) {
                        STAR => {
                            q.skip();
                            arity(k)
                        }
                        f if f == k => {
                            q.enter(st);
                            0
                        }
                        _ => continue,
                    }
                };
                stack.push((n, o + 1, q, left));
                continue;
            }
            // every child gets the position past the query's variable and
            // skips its own stored term: `left` and the arity of its key
            let left = if left > 0 {
                left - 1
            } else {
                let Some(t) = q.next() else {
                    out.extend_from_slice(&node.items);
                    continue;
                };
                let f = key(st, t);
                if f != STAR {
                    // one symbol only
                    let c = node.child(f);
                    if c != NONE {
                        q.enter(st);
                        stack.push((c, 0, q, 0));
                    }
                    continue;
                }
                q.skip();
                0
            };
            if node.star != NONE {
                stack.push((node.star, 0, q.clone(), left));
            }
            for &(k, c) in &node.kids {
                stack.push((c, 0, q.clone(), left + arity(k)));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retrieves_generalizations_only() {
        let mut st = Store::new();
        let f = st.sym("f", 2, false);
        let g = st.sym("g", 1, false);
        let a0 = st.sym("a", 0, false);
        let a = st.app(a0, vec![]);
        let (x, y) = (st.var(0), st.var(1));
        let ga = st.app(g, vec![a]);
        let gx = st.app(g, vec![x]);
        let fxy = st.app(f, vec![x, y]);
        let fga_a = st.app(f, vec![ga, a]);
        let fgx_x = st.app(f, vec![gx, x]);
        let mut t = DTree::new();
        t.insert(&st, &[fxy], 1); // f(X,Y)
        t.insert(&st, &[fgx_x], 2); // f(g(X),X)
        t.insert(&st, &[x], 3); // X
        t.insert(&st, &[ga], 4); // g(a)
        let mut out = Vec::new();
        t.generalizations(&st, &[fga_a], &mut out);
        out.sort();
        assert_eq!(out, vec![1, 2, 3]);
        out.clear();
        t.generalizations(&st, &[gx], &mut out);
        assert_eq!(out, vec![3]); // g(a) is not more general than g(X)
        out.clear();
        t.generalizations(&st, &[fxy], &mut out);
        out.sort();
        assert_eq!(out, vec![1, 3]);
    }

    /// A random term over f/2, g/1, a, b and three variables, of depth at
    /// most `d`.
    fn random_term(
        st: &mut Store,
        next: &mut dyn FnMut(u64) -> u64,
        syms: (u32, u32, u32, u32),
        d: u32,
    ) -> TermId {
        let (f, g, a0, b0) = syms;
        match if d == 0 { 3 + next(3) } else { next(6) } {
            0 | 1 => {
                let (x, y) = (random_term(st, next, syms, d - 1), random_term(st, next, syms, d - 1));
                st.app(f, vec![x, y])
            }
            2 => {
                let x = random_term(st, next, syms, d - 1);
                st.app(g, vec![x])
            }
            3 => st.app(a0, vec![]),
            4 => st.app(b0, vec![]),
            _ => {
                let v = next(3) as u32;
                st.var(v)
            }
        }
    }

    /// Does `p` match onto `t` with every variable occurrence taken apart?
    fn linear(st: &Store, p: TermId, t: TermId) -> bool {
        match (&st.terms[p as usize].node, &st.terms[t as usize].node) {
            (TermNode::Var(_), _) => true,
            (TermNode::App(pf, ps), TermNode::App(tf, ts)) => {
                pf == tf && ps.iter().zip(ts.iter()).all(|(&x, &y)| linear(st, x, y))
            }
            _ => false,
        }
    }

    /// 300 random lists of two terms stored, 300 random queries: the
    /// candidates of each are the lists that `wanted` accepts (stored,
    /// query), while inserts split the compressed tails.
    fn agrees_with_linear(
        query: fn(&mut DTree, &Store, &[TermId], &mut Vec<u32>),
        wanted: fn(&Store, TermId, TermId) -> bool,
    ) {
        let mut st = Store::new();
        let f = st.sym("f", 2, false);
        let g = st.sym("g", 1, false);
        let a0 = st.sym("a", 0, false);
        let b0 = st.sym("b", 0, false);
        let mut seed = 0x2545f4914f6cdd1du64;
        let mut next = move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        let syms = (f, g, a0, b0);
        let stored: Vec<Vec<TermId>> =
            (0..300).map(|_| (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect()).collect();
        let mut t = DTree::new();
        for (i, s) in stored.iter().enumerate() {
            t.insert(&st, s, i as u32);
        }
        let mut found = 0;
        for _ in 0..300 {
            let q: Vec<TermId> = (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect();
            let mut want: Vec<u32> = (0..stored.len() as u32)
                .filter(|&i| stored[i as usize].iter().zip(q.iter()).all(|(&p, &x)| wanted(&st, p, x)))
                .collect();
            let mut got = Vec::new();
            query(&mut t, &st, &q, &mut got);
            got.sort();
            want.sort();
            assert_eq!(got, want);
            found += got.len();
        }
        assert!(found >= 50, "too few matches to test: {found}");
    }

    /// The generalizations are the stored lists that match the query with
    /// every variable occurrence taken apart.
    #[test]
    fn agrees_with_linear_matching() {
        agrees_with_linear(DTree::generalizations, linear);
    }

    /// The instances are the stored lists that the query matches with
    /// every variable occurrence taken apart.
    #[test]
    fn instances_agree_with_linear_matching() {
        agrees_with_linear(DTree::instances, |st, p, x| linear(st, x, p));
    }

    /// A query that is not flattened has the generalizations of one that
    /// is, in the same order; a query far too large to flatten has its
    /// generalizations.
    #[test]
    fn reading_agrees_with_flattening() {
        agrees_with_linear(|t, st, q, out| t.retrieve_reading(st, q, out), linear);
        // in the same order
        let mut st = Store::new();
        let syms =
            (st.sym("f", 2, false), st.sym("g", 1, false), st.sym("a", 0, false), st.sym("b", 0, false));
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut next = move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        let mut t = DTree::new();
        for i in 0..300 {
            let s: Vec<TermId> = (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect();
            t.insert(&st, &s, i);
        }
        let (mut flat, mut read) = (Vec::new(), Vec::new());
        for _ in 0..300 {
            let q: Vec<TermId> = (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect();
            t.generalizations(&st, &q, &mut flat);
            t.retrieve_reading(&st, &q, &mut read);
        }
        assert_eq!(flat, read);
        assert!(flat.len() >= 50, "too few matches to test: {}", flat.len());
        let mut st = Store::new();
        let f = st.sym("f", 2, false);
        let g = st.sym("g", 2, false);
        let (a0, b0) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b) = (st.app(a0, vec![]), st.app(b0, vec![]));
        let (x, y, z) = (st.var(0), st.var(1), st.var(2));
        let (gxy, ga_x) = (st.app(g, vec![x, y]), st.app(g, vec![a, x]));
        let ggxy_z = st.app(g, vec![gxy, z]);
        let mut t = DTree::new();
        for (i, (s, u)) in [(x, a), (gxy, a), (ggxy_z, a), (a, a), (ga_x, a), (x, b)].into_iter().enumerate()
        {
            let stored = st.app(f, vec![s, u]);
            t.insert(&st, &[stored], i as u32);
        }
        // d = g(d', d') 40 times from a: 2^40 leaves
        let d = (0..40).fold(a, |d, _| st.app(g, vec![d, d]));
        let query = st.app(f, vec![d, a]);
        let mut out = Vec::new();
        t.generalizations(&st, &[query], &mut out);
        out.sort();
        assert_eq!(out, [0, 1, 2]);
        let mut flat = Vec::new();
        for q in [st.app(f, vec![ggxy_z, a]), st.app(f, vec![ga_x, a]), st.app(f, vec![x, b])] {
            out.clear();
            t.retrieve_reading(&st, &[q], &mut out);
            t.generalizations(&st, &[q], &mut flat);
            assert_eq!(out, flat);
            assert!(!out.is_empty());
            flat.clear();
        }
    }

    /// A query of instances that is not flattened has the instances of one
    /// that is, in the same order; a query far too large to flatten is read
    /// only as deep as the stored lists go.
    #[test]
    fn instances_reading_agrees_with_flattening() {
        agrees_with_linear(|t, st, q, out| t.instances_reading(st, q, out), |st, p, x| linear(st, x, p));
        // in the same order
        let mut st = Store::new();
        let syms =
            (st.sym("f", 2, false), st.sym("g", 1, false), st.sym("a", 0, false), st.sym("b", 0, false));
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut next = move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        let mut t = DTree::new();
        for i in 0..300 {
            let s: Vec<TermId> = (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect();
            t.insert(&st, &s, i);
        }
        let (mut flat, mut read) = (Vec::new(), Vec::new());
        for _ in 0..300 {
            let q: Vec<TermId> = (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect();
            t.instances(&st, &q, &mut flat);
            t.instances_reading(&st, &q, &mut read);
        }
        assert_eq!(flat, read);
        assert!(flat.len() >= 50, "too few matches to test: {}", flat.len());
        // d = g(d', d') 40 times from a: 2^40 leaves
        let mut st = Store::new();
        let f = st.sym("f", 2, false);
        let g = st.sym("g", 2, false);
        let (a0, b0) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b) = (st.app(a0, vec![]), st.app(b0, vec![]));
        let (x, y) = (st.var(0), st.var(1));
        let d3 = (0..3).fold(a, |d, _| st.app(g, vec![d, d]));
        let d = (0..37).fold(d3, |d, _| st.app(g, vec![d, d]));
        let gxy = st.app(g, vec![x, y]);
        let mut t = DTree::new();
        let stored = [[d3, a], [d3, b], [x, a], [gxy, b], [a, a], [b, d3]];
        for (i, s) in stored.iter().enumerate() {
            let s = st.app(f, s.to_vec());
            t.insert(&st, &[s], i as u32);
        }
        // none is an instance: d3 is d down to depth 3 only
        let mut out = Vec::new();
        for q in [st.app(f, vec![d, y]), st.app(f, vec![y, d]), st.app(f, vec![d, d])] {
            t.instances(&st, &[q], &mut out);
            assert!(out.is_empty());
        }
        // d3 in a query of instances small enough to flatten
        let q = st.app(f, vec![d3, x]);
        t.instances(&st, &[q], &mut out);
        out.sort();
        assert_eq!(out, [0, 1]);
    }

    /// `t` with some of its subterms below the root replaced by variables:
    /// a term of which `t` is an instance.
    fn generalize(st: &mut Store, t: TermId, next: &mut dyn FnMut(u64) -> u64) -> TermId {
        let TermNode::App(f, xs) = st.terms[t as usize].node.clone() else { return t };
        let ys = xs
            .iter()
            .map(|&x| if next(3) == 0 { st.var(next(4) as u32) } else { generalize(st, x, next) })
            .collect();
        st.app(f, ys)
    }

    /// On random shared terms, much larger as trees than as dags, the
    /// readings find the candidates of the flattenings, in the same order,
    /// and these are the stored lists that match with every variable
    /// occurrence taken apart.
    #[test]
    fn readings_agree_on_shared_terms() {
        let mut st = Store::new();
        let pool = crate::under::tests::shared_terms(&mut st, 0x5851f42d4c957f2d, 300, 4000);
        let mut seed = 0xda942042e4dd58b5u64;
        let mut next = move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        // pairs of pool terms, each stored with a generalization of it
        let mut lists: Vec<Vec<TermId>> = Vec::new();
        for _ in 0..150 {
            let l = vec![pool[next(300) as usize], pool[next(300) as usize]];
            let more = l.iter().map(|&x| generalize(&mut st, x, &mut next)).collect();
            lists.extend([l, more]);
        }
        let mut t = DTree::new();
        for (i, l) in lists.iter().enumerate() {
            t.insert(&st, l, i as u32);
        }
        let fits = |st: &Store, p: &[TermId], q: &[TermId]| p.iter().zip(q).all(|(&p, &x)| linear(st, p, x));
        let (mut gens, mut insts) = (0, 0);
        for k in 0..600 {
            // a stored list, a generalization of one, or two pool terms
            let l = lists[next(300) as usize].clone();
            let q: Vec<TermId> = match k % 3 {
                0 => l,
                1 => l.iter().map(|&x| generalize(&mut st, x, &mut next)).collect(),
                _ => vec![pool[next(300) as usize], pool[next(300) as usize]],
            };
            let (mut flat, mut read) = (Vec::new(), Vec::new());
            t.generalizations(&st, &q, &mut flat);
            t.retrieve_reading(&st, &q, &mut read);
            assert_eq!(flat, read);
            let want: Vec<u32> =
                (0..lists.len() as u32).filter(|&i| fits(&st, &lists[i as usize], &q)).collect();
            flat.sort();
            assert_eq!(flat, want);
            gens += flat.len();
            let (mut flat, mut read) = (Vec::new(), Vec::new());
            t.instances(&st, &q, &mut flat);
            t.instances_reading(&st, &q, &mut read);
            assert_eq!(flat, read);
            let want: Vec<u32> =
                (0..lists.len() as u32).filter(|&i| fits(&st, &q, &lists[i as usize])).collect();
            flat.sort();
            assert_eq!(flat, want);
            insts += flat.len();
        }
        assert!(gens >= 400 && insts >= 400, "too few matches to test: {gens}, {insts}");
    }

    /// A query with a symbol of a huge arity, as epsilon terms with many
    /// parameters have, is read as it is flattened.
    #[test]
    fn readings_agree_on_a_huge_arity() {
        let mut st = Store::new();
        let n = 100_000;
        let k = st.sym("k", n, false);
        let (a0, b0) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b, x) = (st.app(a0, vec![]), st.app(b0, vec![]), st.var(0));
        let mut args = vec![a; n as usize];
        let kas = st.app(k, args.clone());
        args[0] = x;
        let kx = st.app(k, args.clone());
        args[n as usize - 1] = b;
        let kxb = st.app(k, args);
        assert!(st.terms[kas as usize].size > FLATTEN_AT_MOST);
        let mut t = DTree::new();
        for (i, s) in [[kas, a], [kx, a], [x, a], [kxb, x], [x, x], [kas, b]].iter().enumerate() {
            t.insert(&st, s, i as u32);
        }
        let (mut flat, mut read) = (Vec::new(), Vec::new());
        for q in [[kas, a], [kx, a], [kxb, b], [kx, x], [x, b]] {
            t.flatten(&st, &q);
            t.retrieve(&mut flat);
            t.retrieve_reading(&st, &q, &mut read);
            assert_eq!(flat, read);
            flat.clear();
            read.clear();
            t.generalizations(&st, &q, &mut read);
            t.flatten(&st, &q);
            t.retrieve(&mut flat);
            assert_eq!(flat, read);
            flat.clear();
            read.clear();
            t.flatten(&st, &q);
            t.retrieve_instances(&st, &mut flat);
            t.instances(&st, &q, &mut read);
            assert_eq!(flat, read);
            flat.clear();
            read.clear();
        }
        let mut out = Vec::new();
        t.generalizations(&st, &[kas, a], &mut out);
        out.sort();
        assert_eq!(out, [0, 1, 2, 4]);
        out.clear();
        t.instances(&st, &[kx, x], &mut out);
        out.sort();
        assert_eq!(out, [0, 1, 5]);
    }

    /// Do the roots of the stored list `p` fit those of the query `q`: the
    /// same symbol, or a variable of `p` (of `q` for instances)?
    fn roots_fit(st: &Store, p: &[TermId], q: &[TermId], instances: bool) -> bool {
        let root = |t: TermId| match &st.terms[t as usize].node {
            TermNode::App(f, _) => Some(*f),
            TermNode::Var(_) => None,
        };
        p.iter().zip(q).all(|(&s, &x)| root(s) == root(x) || root(if instances { x } else { s }).is_none())
    }

    /// With the lists over `large` symbols beside the tree, each query
    /// finds the candidates of a tree that holds every list (`new()`):
    /// those of the lists in the tree first, in the same order, then the
    /// lists beside it whose argument roots fit the query's, in the order
    /// of insertion. So no list that matches linearly is lost. Returns how
    /// many matches it found beside the tree.
    fn side_lists_agree(st: &Store, lists: &[Vec<TermId>], queries: &[Vec<TermId>], large: u32) -> usize {
        let (mut all, mut cut) = (DTree::new(), DTree::with_large(large));
        for (i, l) in lists.iter().enumerate() {
            all.insert(st, l, i as u32);
            cut.insert(st, l, i as u32);
        }
        let side: Vec<u32> =
            (0..lists.len() as u32).filter(|&i| list_size(st, &lists[i as usize]) > large).collect();
        assert!(side.len() >= 50 && lists.len() - side.len() >= 50, "{} beside the tree", side.len());
        assert_eq!(cut.side.len(), side.len());
        let fits = |p: &[TermId], q: &[TermId]| p.iter().zip(q).all(|(&p, &x)| linear(st, p, x));
        let mut beside = 0;
        for q in queries {
            for instances in [false, true] {
                let (mut tree, mut got) = (Vec::new(), Vec::new());
                if instances {
                    all.instances(st, q, &mut tree);
                    cut.instances(st, q, &mut got);
                } else {
                    all.generalizations(st, q, &mut tree);
                    cut.generalizations(st, q, &mut got);
                }
                tree.retain(|i| !side.contains(i));
                let mut want = tree;
                want.extend(side.iter().filter(|&&i| roots_fit(st, &lists[i as usize], q, instances)));
                assert_eq!(got, want);
                for (i, l) in lists.iter().enumerate() {
                    let matches = if instances { fits(q, l) } else { fits(l, q) };
                    if matches {
                        assert!(got.contains(&(i as u32)));
                        beside += side.contains(&(i as u32)) as usize;
                    }
                }
            }
        }
        beside
    }

    /// Lists beside the tree, on the random lists of `agrees_with_linear`
    /// (those of more than 3 symbols) and on random shared terms (those of
    /// more than 1000 symbols as trees).
    #[test]
    fn side_lists_lose_no_match() {
        let mut st = Store::new();
        let syms =
            (st.sym("f", 2, false), st.sym("g", 1, false), st.sym("a", 0, false), st.sym("b", 0, false));
        let mut seed = 0x2545f4914f6cdd1du64;
        let mut next = move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        let mut random_lists = |st: &mut Store, n: usize| -> Vec<Vec<TermId>> {
            (0..n).map(|_| (0..2).map(|_| random_term(st, &mut next, syms, 3)).collect()).collect()
        };
        let lists = random_lists(&mut st, 300);
        let queries = random_lists(&mut st, 300);
        let beside = side_lists_agree(&st, &lists, &queries, 3);
        assert!(beside >= 50, "too few matches beside the tree: {beside}");
        // shared terms, each stored with a generalization of it
        let mut st = Store::new();
        let pool = crate::under::tests::shared_terms(&mut st, 0x5851f42d4c957f2d, 300, 4000);
        let mut seed = 0xda942042e4dd58b5u64;
        let mut next = move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        let mut lists: Vec<Vec<TermId>> = Vec::new();
        for _ in 0..150 {
            let l = vec![pool[next(300) as usize], pool[next(300) as usize]];
            let more = l.iter().map(|&x| generalize(&mut st, x, &mut next)).collect();
            lists.extend([l, more]);
        }
        let mut queries = Vec::new();
        for k in 0..300 {
            let l = lists[next(300) as usize].clone();
            queries.push(match k % 3 {
                0 => l,
                1 => l.iter().map(|&x| generalize(&mut st, x, &mut next)).collect(),
                _ => vec![pool[next(300) as usize], pool[next(300) as usize]],
            });
        }
        let beside = side_lists_agree(&st, &lists, &queries, 1000);
        assert!(beside >= 50, "too few matches beside the tree: {beside}");
    }

    /// A stored list of 2^40 symbols goes beside the tree at once, and is a
    /// candidate after those of the tree, for small and huge queries; the
    /// caller's matching of it is exact.
    #[test]
    fn huge_lists_go_beside_the_tree() {
        use crate::subsume::match_term;
        let mut st = Store::new();
        let (f, g) = (st.sym("f", 2, false), st.sym("g", 2, false));
        let (a0, b0) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b) = (st.app(a0, vec![]), st.app(b0, vec![]));
        let (x, y) = (st.var(0), st.var(1));
        // d(t) = g(d', d') 40 times from t: 2^40 copies of t
        let mut d = |t: TermId| (0..40).fold(t, |d, _| st.app(g, vec![d, d]));
        let (dx, da, db) = (d(x), d(a), d(b));
        let gxy = st.app(g, vec![x, y]);
        let mut t = DTree::with_large(crate::under::LARGE);
        let stored = [[x, y], [dx, y], [gxy, a], [da, a], [a, y]];
        for (i, s) in stored.iter().enumerate() {
            let s = st.app(f, s.to_vec());
            t.insert(&st, &[s], i as u32);
        }
        t.insert(&st, &[x], 5);
        assert_eq!(t.side.len(), 2);
        let mut out = Vec::new();
        // generalizations of f(d(a), a), read as they go
        let fda_a = st.app(f, vec![da, a]);
        t.generalizations(&st, &[fda_a], &mut out);
        out[..3].sort();
        assert_eq!(out, [0, 2, 5, 1, 3]);
        let (mut bind, mut trail) = (vec![None; 2], Vec::new());
        let fdx_y = st.app(f, vec![dx, y]);
        assert!(match_term(&st, fdx_y, fda_a, &mut bind, &mut trail));
        assert_eq!(bind, [Some(a), Some(a)]);
        // f(d(b), a): both huge lists fit by their roots, one matches
        out.clear();
        let fdb_a = st.app(f, vec![db, a]);
        t.generalizations(&st, &[fdb_a], &mut out);
        out[..3].sort();
        assert_eq!(out, [0, 2, 5, 1, 3]);
        let fda_a_stored = st.app(f, vec![da, a]);
        assert!(!match_term(&st, fda_a_stored, fdb_a, &mut vec![None; 2], &mut Vec::new()));
        assert!(match_term(&st, fdx_y, fdb_a, &mut vec![None; 2], &mut Vec::new()));
        // instances of a small query, then of a huge one
        out.clear();
        let fxy = st.app(f, vec![x, y]);
        t.instances(&st, &[fxy], &mut out);
        out[..3].sort();
        assert_eq!(out, [0, 2, 4, 1, 3]);
        out.clear();
        t.instances(&st, &[fdx_y], &mut out);
        assert_eq!(out, [1, 3]);
        // a tree made with `new()` keeps every list in it
        assert_eq!(DTree::new().large, u32::MAX);
    }

    /// Queries that are chains far deeper than any test of a 2^40 term are
    /// read without recursion: on a thread with a small stack, the readings
    /// give the vectors that the flattenings give on a large one, and those
    /// hold the stored lists that match with every variable occurrence
    /// taken apart.
    #[test]
    fn deep_queries_are_read_on_a_small_stack() {
        let mut st = Store::new();
        let (f, g) = (st.sym("f", 2, false), st.sym("g", 1, false));
        let (a0, b0) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b, x, y) = (st.app(a0, vec![]), st.app(b0, vec![]), st.var(0), st.var(1));
        // g(g(..t..)) and f(f(..t.., b), b), k levels deep
        let unary = |st: &mut Store, k: usize, t: TermId| (0..k).fold(t, |t, _| st.app(g, vec![t]));
        let binary = |st: &mut Store, k: usize, t: TermId| (0..k).fold(t, |t, _| st.app(f, vec![t, b]));
        let mut lists = Vec::new();
        for k in [0, 1, 5, 1000, 9000] {
            lists.push(vec![unary(&mut st, k, x), a]);
            lists.push(vec![unary(&mut st, k, a), y]);
            lists.push(vec![binary(&mut st, k, x), x]);
            lists.push(vec![binary(&mut st, k, a), b]);
        }
        let fxy = st.app(f, vec![x, y]);
        lists.push(vec![fxy, x]);
        let mut queries = Vec::new();
        for k in [3, 9000, 70_000, 150_000] {
            let (u, v) = (unary(&mut st, k, a), unary(&mut st, k, x));
            let (p, r) = (binary(&mut st, k, a), binary(&mut st, k, x));
            queries.extend([vec![u, a], vec![v, y], vec![p, b], vec![r, x], vec![x, u], vec![y, p]]);
        }
        assert!(queries.iter().filter(|q| list_size(&st, q) > FLATTEN_AT_MOST).count() >= 12);
        let (st, lists, queries) = (&st, &lists, &queries);
        // the tree and the flattenings recurse as deep as the terms
        let mut t = DTree::new();
        let want = std::thread::scope(|s| {
            let flattened = || {
                for (i, l) in lists.iter().enumerate() {
                    t.insert(st, l, i as u32);
                }
                let mut want = Vec::new();
                for q in queries {
                    let (mut gens, mut insts) = (Vec::new(), Vec::new());
                    t.flatten(st, q);
                    t.retrieve(&mut gens);
                    t.retrieve_instances(st, &mut insts);
                    for (i, l) in lists.iter().enumerate() {
                        let fits =
                            |p: &[TermId], q: &[TermId]| p.iter().zip(q).all(|(&p, &x)| linear(st, p, x));
                        assert_eq!(gens.contains(&(i as u32)), fits(l, q));
                        assert_eq!(insts.contains(&(i as u32)), fits(q, l));
                    }
                    want.push((gens, insts));
                }
                want
            };
            std::thread::Builder::new()
                .stack_size(512 << 20)
                .spawn_scoped(s, flattened)
                .unwrap()
                .join()
                .unwrap()
        });
        let found: usize = want.iter().map(|(g, i)| g.len() + i.len()).sum();
        assert!(found >= 80, "too few matches to test: {found}");
        let got = std::thread::scope(|s| {
            let read = || {
                let mut got = Vec::new();
                for q in queries {
                    let (mut gens, mut insts) = (Vec::new(), Vec::new());
                    t.retrieve_reading(st, q, &mut gens);
                    t.instances_reading(st, q, &mut insts);
                    if list_size(st, q) > FLATTEN_AT_MOST {
                        let (mut g2, mut i2) = (Vec::new(), Vec::new());
                        t.generalizations(st, q, &mut g2);
                        t.instances(st, q, &mut i2);
                        assert_eq!((&g2, &i2), (&gens, &insts));
                    }
                    got.push((gens, insts));
                }
                got
            };
            std::thread::Builder::new().stack_size(256 << 10).spawn_scoped(s, read).unwrap().join().unwrap()
        });
        assert_eq!(got, want);
    }

    /// On random lists of 0 to 3 terms with shared subterms, at every bound
    /// from 0 to none: the readings give the vectors of the flattenings,
    /// each item at most once, with every list that matches linearly; and a
    /// tree `with_large(n)` gives those of `new()` without the lists beside
    /// it, then the lists beside it whose roots fit, in the order of
    /// insertion. A list is stored twice, under two items.
    #[test]
    fn side_lists_and_readings_agree_at_every_bound() {
        let (mut beside, mut matches) = (0, 0);
        for k in 1..=40u64 {
            let mut st = Store::new();
            let pool =
                crate::under::tests::shared_terms(&mut st, k.wrapping_mul(0x9e3779b97f4a7c15), 200, 400);
            let mut seed = k ^ 0xda942042e4dd58b5;
            let mut next = move |m: u64| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed % m
            };
            let len = (k % 4) as usize;
            // pool terms, and now and then a variable, also at the roots
            let vars: Vec<TermId> = (0..4).map(|v| st.var(v)).collect();
            let pick = |next: &mut dyn FnMut(u64) -> u64| -> Vec<TermId> {
                let one = |next: &mut dyn FnMut(u64) -> u64| match next(6) {
                    0 => vars[next(4) as usize],
                    _ => pool[next(pool.len() as u64) as usize],
                };
                (0..len).map(|_| one(next)).collect()
            };
            let more = |st: &mut Store, l: &[TermId], next: &mut dyn FnMut(u64) -> u64| -> Vec<TermId> {
                let one = |st: &mut Store, x: TermId, next: &mut dyn FnMut(u64) -> u64| match next(6) {
                    0 => vars[next(4) as usize],
                    _ => generalize(st, x, next),
                };
                l.iter().map(|&x| one(st, x, next)).collect()
            };
            let mut lists: Vec<Vec<TermId>> = Vec::new();
            for _ in 0..120 {
                let l = pick(&mut next);
                let m = more(&mut st, &l, &mut next);
                lists.extend([l, m]);
            }
            lists.push(lists[0].clone());
            let mut queries = Vec::new();
            for j in 0..150 {
                let l = lists[next(lists.len() as u64) as usize].clone();
                queries.push(match j % 3 {
                    0 => l,
                    1 => more(&mut st, &l, &mut next),
                    _ => pick(&mut next),
                });
            }
            let mut all = DTree::new();
            let mut cut: Vec<(u32, DTree)> =
                [0, 1, 3, 8, 20, 60, 150, u32::MAX].into_iter().map(|n| (n, DTree::with_large(n))).collect();
            for (i, l) in lists.iter().enumerate() {
                all.insert(&st, l, i as u32);
                for (_, t) in &mut cut {
                    t.insert(&st, l, i as u32);
                }
            }
            let fits = |p: &[TermId], q: &[TermId]| p.iter().zip(q).all(|(&p, &x)| linear(&st, p, x));
            for q in &queries {
                for instances in [false, true] {
                    let (mut flat, mut read) = (Vec::new(), Vec::new());
                    all.flatten(&st, q);
                    if instances {
                        all.retrieve_instances(&st, &mut flat);
                        all.instances_reading(&st, q, &mut read);
                    } else {
                        all.retrieve(&mut flat);
                        all.retrieve_reading(&st, q, &mut read);
                    }
                    assert_eq!(flat, read);
                    let mut once = flat.clone();
                    once.sort();
                    once.dedup();
                    assert_eq!(once.len(), flat.len());
                    for (i, l) in lists.iter().enumerate() {
                        if if instances { fits(q, l) } else { fits(l, q) } {
                            assert!(flat.contains(&(i as u32)));
                            matches += 1;
                        }
                    }
                    for (n, t) in &mut cut {
                        let side = |i: u32| list_size(&st, &lists[i as usize]) > *n;
                        let mut want: Vec<u32> = flat.iter().copied().filter(|&i| !side(i)).collect();
                        let fit = |&i: &u32| side(i) && roots_fit(&st, &lists[i as usize], q, instances);
                        want.extend((0..lists.len() as u32).filter(fit));
                        beside += want.iter().filter(|&&i| side(i)).count();
                        let mut got = Vec::new();
                        if instances {
                            t.instances(&st, q, &mut got);
                        } else {
                            t.generalizations(&st, q, &mut got);
                        }
                        assert_eq!(got, want, "bound {n}");
                    }
                }
            }
        }
        assert!(
            beside >= 1_000_000 && matches >= 500_000,
            "too few to test: {beside} beside, {matches} matches"
        );
    }
}
