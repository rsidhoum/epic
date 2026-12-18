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

use crate::store::{Store, TermId, TermNode};

const STAR: u32 = u32::MAX;
const NONE: u32 = u32::MAX;

/// The largest query, as a tree, that `generalizations` flattens. A larger
/// one may be a small term whose subterms repeat each other (the
/// parameters of nested epsilon terms do), with a flattening far too long
/// to write: it is read as the retrieval goes (`retrieve_reading`).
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
        DTree { nodes: vec![Node::new()], flat: Vec::new(), skip: Vec::new(), stack: Vec::new() }
    }

    fn flatten(&mut self, st: &Store, args: &[TermId]) {
        self.flat.clear();
        self.skip.clear();
        for &a in args {
            walk(st, a, &mut self.flat, &mut self.skip);
        }
    }

    pub fn insert(&mut self, st: &Store, args: &[TermId], item: u32) {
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
    /// `args` (each one at most once).
    pub fn generalizations(&mut self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        let size = args.iter().fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size));
        if size > FLATTEN_AT_MOST {
            return self.retrieve_reading(st, args, out);
        }
        self.flatten(st, args);
        self.retrieve(out);
    }

    /// The items stored under argument lists that may be instances of
    /// `args` (each one at most once). Where the query has a variable, a
    /// whole stored term is skipped: `left` counts the terms still to skip,
    /// by the arities of the symbols met.
    pub fn instances(&mut self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        self.flatten(st, args);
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

    /// `retrieve` for the query `args` not flattened: a position in it is
    /// the list of the subterms still to read, the next one last, so that
    /// the parts that a variable of the tree skips are never read. The
    /// candidates are those of `retrieve`, in the same order.
    fn retrieve_reading(&self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        let key = |t: TermId| match &st.terms[t as usize].node {
            TermNode::App(f, _) => *f,
            TermNode::Var(_) => STAR,
        };
        // past the symbol of the next subterm, into its arguments
        let enter = |q: &mut Vec<TermId>| {
            if let Some(t) = q.pop()
                && let TermNode::App(_, xs) = &st.terms[t as usize].node
            {
                q.extend(xs.iter().rev());
            }
        };
        let mut stack: Vec<(u32, u32, Vec<TermId>)> = vec![(0, 0, args.iter().rev().copied().collect())];
        while let Some((n, o, mut q)) = stack.pop() {
            let node = &self.nodes[n as usize];
            if (o as usize) < node.tail.len() {
                let Some(&t) = q.last() else { continue };
                let k = node.tail[o as usize];
                if k == STAR {
                    q.pop();
                } else if key(t) == k {
                    enter(&mut q);
                } else {
                    continue;
                }
                stack.push((n, o + 1, q));
                continue;
            }
            let Some(&t) = q.last() else {
                out.extend_from_slice(&node.items);
                continue;
            };
            if node.star != NONE {
                let mut past = q.clone();
                past.pop();
                stack.push((node.star, 0, past));
            }
            let k = key(t);
            if k != STAR {
                let c = node.child(k);
                if c != NONE {
                    enter(&mut q);
                    stack.push((c, 0, q));
                }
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
}
