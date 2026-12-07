//! Perfect discrimination tree for retrieving generalizations: as in
//! `dtree`, argument lists are flattened in preorder, but each variable of
//! a stored list keeps its identity (numbered in order of first
//! occurrence), and retrieval checks that a repeated variable meets equal
//! subterms of the query. Every item found is a generalization of the
//! query, with no matching left to the caller. Instances are retrieved
//! too: a variable of the query skips one stored term, and a repeated one
//! must meet the same keys again.
//!
//! Paths are compressed: the keys below a node down to its next branching
//! point are kept in the node (`tail`), not as a chain of nodes with one
//! child each. A position in the tree is a node and an offset into its
//! tail; the stored lists of one tree have the same number of terms, so
//! none is a prefix of another, and items sit at branching points.

use crate::store::{Store, TermId, TermNode};

const STAR: u32 = u32::MAX;
const NONE: u32 = u32::MAX;
/// The key of variable `k` of a stored list is `VAR | k`.
const VAR: u32 = 1 << 31;

#[derive(Default)]
struct Node {
    /// The keys after the edge into this node, before its children.
    tail: Vec<u32>,
    /// Children for variables: (variable number, child).
    vars: Vec<(u32, u32)>,
    /// Children for function symbols, sorted by symbol: (symbol, child).
    kids: Vec<(u32, u32)>,
    items: Vec<u32>,
}

/// A node and an offset into its tail; at the tail's end, the node's
/// branching point.
type Pos = (u32, u32);

pub struct PDTree {
    nodes: Vec<Node>,
    /// The query, flattened: symbols, `STAR` for a variable, with the
    /// variable's identity (`vid`, 0 for a symbol) and the end of the
    /// subterm at each position (`skip`).
    flat: Vec<u32>,
    vid: Vec<u64>,
    skip: Vec<u32>,
    /// Per variable of the stored list being followed: the query position
    /// it stands for, or `NONE`.
    bind: Vec<u32>,
}

/// The keys of the stored term `t`, its variables numbered in `vmap` order.
fn pattern(st: &Store, t: TermId, out: &mut Vec<u32>, vmap: &mut Vec<u32>) {
    match &st.terms[t as usize].node {
        TermNode::Var(v) => {
            let k = match vmap.iter().position(|&x| x == *v) {
                Some(k) => k,
                None => {
                    vmap.push(*v);
                    vmap.len() - 1
                }
            };
            out.push(VAR | k as u32);
        }
        TermNode::App(f, xs) => {
            debug_assert!(*f & VAR == 0);
            out.push(*f);
            for &x in xs.iter() {
                pattern(st, x, out, vmap);
            }
        }
    }
}

/// Flatten the query term `t` of bank `b` under `deref`.
fn walk_by(
    st: &Store,
    t: TermId,
    b: u8,
    deref: &dyn Fn(TermId, u8) -> (TermId, u8),
    flat: &mut Vec<u32>,
    vid: &mut Vec<u64>,
    skip: &mut Vec<u32>,
) {
    let (t, b) = deref(t, b);
    let i = flat.len();
    skip.push(0);
    match &st.terms[t as usize].node {
        TermNode::Var(v) => {
            flat.push(STAR);
            vid.push(((b as u64) << 32 | *v as u64) + 1);
        }
        TermNode::App(f, xs) => {
            flat.push(*f);
            vid.push(0);
            for &x in xs.iter() {
                walk_by(st, x, b, deref, flat, vid, skip);
            }
        }
    }
    skip[i] = flat.len() as u32;
}

impl Node {
    /// The child for `key` at the branching point.
    fn child(&self, key: u32) -> Option<u32> {
        if key & VAR != 0 {
            self.vars.iter().find(|&&(k, _)| k == key & !VAR).map(|&(_, c)| c)
        } else {
            self.kids.binary_search_by_key(&key, |&(f, _)| f).ok().map(|i| self.kids[i].1)
        }
    }

    fn add_child(&mut self, key: u32, c: u32) {
        if key & VAR != 0 {
            self.vars.push((key & !VAR, c));
        } else {
            let i = self.kids.binary_search_by_key(&key, |&(f, _)| f).unwrap_err();
            self.kids.insert(i, (key, c));
        }
    }
}

impl PDTree {
    pub fn new() -> Self {
        PDTree {
            nodes: vec![Node::default()],
            flat: Vec::new(),
            vid: Vec::new(),
            skip: Vec::new(),
            bind: Vec::new(),
        }
    }

    pub fn insert(&mut self, st: &Store, args: &[TermId], item: u32) {
        let mut keys = Vec::new();
        let mut vmap = Vec::new();
        for &a in args {
            pattern(st, a, &mut keys, &mut vmap);
        }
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
                    vars: std::mem::take(&mut node.vars),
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
            match self.nodes[n].child(keys[i]) {
                Some(c) => {
                    n = c as usize;
                    i += 1;
                }
                None => {
                    let c = self.nodes.len() as u32;
                    self.nodes.push(Node {
                        tail: keys[i + 1..].to_vec(),
                        items: vec![item],
                        ..Default::default()
                    });
                    self.nodes[n].add_child(keys[i], c);
                    return;
                }
            }
        }
    }

    /// The position after `key` from `p`, if any.
    fn step(&self, (n, o): Pos, key: u32) -> Option<Pos> {
        let node = &self.nodes[n as usize];
        if (o as usize) < node.tail.len() {
            (node.tail[o as usize] == key).then_some((n, o + 1))
        } else {
            node.child(key).map(|c| (c, 0))
        }
    }

    /// Does `found` hold for some item stored under a generalization of
    /// `args` (variables of bank `bank`) under a substitution, given as
    /// `deref`? The search stops at the first.
    pub fn any_generalization_by(
        &mut self,
        st: &Store,
        args: &[TermId],
        bank: u8,
        deref: &dyn Fn(TermId, u8) -> (TermId, u8),
        found: &mut dyn FnMut(u32) -> bool,
    ) -> bool {
        self.flat.clear();
        self.vid.clear();
        self.skip.clear();
        for &a in args {
            walk_by(st, a, bank, deref, &mut self.flat, &mut self.vid, &mut self.skip);
        }
        self.go((0, 0), 0, found)
    }

    /// `any_generalization_by` of `args` as they are.
    pub fn any_generalization(
        &mut self,
        st: &Store,
        args: &[TermId],
        found: &mut dyn FnMut(u32) -> bool,
    ) -> bool {
        self.any_generalization_by(st, args, 0, &|t, b| (t, b), found)
    }

    /// Every item stored under an instance of `args` (whose variables are
    /// numbered `0..`), into `out`.
    pub fn instances(&self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        let mut q = Vec::new();
        let mut vmap = Vec::new();
        for &a in args {
            pattern(st, a, &mut q, &mut vmap);
        }
        let mut qbind: Vec<Option<(u32, u32)>> = vec![None; vmap.len()];
        self.inst(st, (0, 0), &q, 0, &mut qbind, &mut Vec::new(), out);
    }

    /// The query from position `i` on, at position `p`. A query variable is
    /// bound to the keys of a stored term, kept in `buf` (start, length):
    /// the keys of the terms skipped so far, a stack.
    #[allow(clippy::too_many_arguments)]
    fn inst(
        &self,
        st: &Store,
        p: Pos,
        q: &[u32],
        i: usize,
        qbind: &mut Vec<Option<(u32, u32)>>,
        buf: &mut Vec<u32>,
        out: &mut Vec<u32>,
    ) {
        let node = &self.nodes[p.0 as usize];
        if i == q.len() {
            if p.1 as usize == node.tail.len() {
                out.extend_from_slice(&node.items);
            }
            return;
        }
        let key = q[i];
        if key & VAR == 0 {
            // a symbol of the query: the same symbol stored (a stored
            // variable here would be more general)
            if let Some(m) = self.step(p, key) {
                self.inst(st, m, q, i + 1, qbind, buf, out);
            }
            return;
        }
        let k = (key & !VAR) as usize;
        if let Some((s, l)) = qbind[k] {
            // a repeated variable: the keys of its first term again
            if let Some(m) = self.follow(p, &buf[s as usize..(s + l) as usize]) {
                self.inst(st, m, q, i + 1, qbind, buf, out);
            }
        } else {
            // its first occurrence: any one stored term
            let start = buf.len() as u32;
            self.skip(st, p, 1, (start, k), q, i, qbind, buf, out);
            qbind[k] = None;
        }
    }

    /// `need` stored terms from `p`, their keys pushed on `buf`; then query
    /// variable `var.1` stands for the keys from `var.0` on, and the query
    /// goes on after position `i`.
    #[allow(clippy::too_many_arguments)]
    fn skip(
        &self,
        st: &Store,
        p: Pos,
        need: usize,
        var: (u32, usize),
        q: &[u32],
        i: usize,
        qbind: &mut Vec<Option<(u32, u32)>>,
        buf: &mut Vec<u32>,
        out: &mut Vec<u32>,
    ) {
        if need == 0 {
            qbind[var.1] = Some((var.0, buf.len() as u32 - var.0));
            self.inst(st, p, q, i + 1, qbind, buf, out);
            return;
        }
        let arity = |key: u32| if key & VAR != 0 { 0 } else { st.syms[key as usize].arity as usize };
        let node = &self.nodes[p.0 as usize];
        if (p.1 as usize) < node.tail.len() {
            let key = node.tail[p.1 as usize];
            buf.push(key);
            self.skip(st, (p.0, p.1 + 1), need - 1 + arity(key), var, q, i, qbind, buf, out);
            buf.pop();
            return;
        }
        for &(k, child) in &node.vars {
            buf.push(VAR | k);
            self.skip(st, (child, 0), need - 1, var, q, i, qbind, buf, out);
            buf.pop();
        }
        for &(f, child) in &node.kids {
            buf.push(f);
            self.skip(st, (child, 0), need - 1 + arity(f), var, q, i, qbind, buf, out);
            buf.pop();
        }
    }

    /// The position reached from `p` by the keys `seq`, if any.
    fn follow(&self, mut p: Pos, seq: &[u32]) -> Option<Pos> {
        for &key in seq {
            p = self.step(p, key)?;
        }
        Some(p)
    }

    /// Are the query subterms at positions `i` and `j` equal?
    fn same(&self, i: u32, j: u32) -> bool {
        let (i, j) = (i as usize, j as usize);
        let (ei, ej) = (self.skip[i] as usize, self.skip[j] as usize);
        ei - i == ej - j && self.flat[i..ei] == self.flat[j..ej] && self.vid[i..ei] == self.vid[j..ej]
    }

    fn go(&mut self, (n, o): Pos, i: u32, found: &mut dyn FnMut(u32) -> bool) -> bool {
        let node = &self.nodes[n as usize];
        if (o as usize) < node.tail.len() {
            if i as usize == self.flat.len() {
                return false;
            }
            let key = node.tail[o as usize];
            return self.go_key(key, (n, o + 1), i, found);
        }
        if i as usize == self.flat.len() {
            return node.items.iter().any(|&it| found(it));
        }
        for vi in 0..self.nodes[n as usize].vars.len() {
            let (k, child) = self.nodes[n as usize].vars[vi];
            if self.go_key(VAR | k, (child, 0), i, found) {
                return true;
            }
        }
        let q = self.flat[i as usize];
        let c = if q == STAR { None } else { self.nodes[n as usize].child(q) };
        c.is_some_and(|c| self.go((c, 0), i + 1, found))
    }

    /// The stored key `key` against the query at position `i`, then on
    /// from `next`.
    fn go_key(&mut self, key: u32, next: Pos, i: u32, found: &mut dyn FnMut(u32) -> bool) -> bool {
        if key & VAR == 0 {
            return self.flat[i as usize] == key && self.go(next, i + 1, found);
        }
        let k = (key & !VAR) as usize;
        if self.bind.len() <= k {
            self.bind.resize(k + 1, NONE);
        }
        let after = self.skip[i as usize];
        if self.bind[k] == NONE {
            self.bind[k] = i;
            let hit = self.go(next, after, found);
            self.bind[k] = NONE;
            hit
        } else {
            self.same(self.bind[k], i) && self.go(next, after, found)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retrieves_exactly_the_generalizations() {
        let mut st = Store::new();
        let f = st.sym("f", 2, false);
        let g = st.sym("g", 1, false);
        let a0 = st.sym("a", 0, false);
        let b0 = st.sym("b", 0, false);
        let a = st.app(a0, vec![]);
        let b = st.app(b0, vec![]);
        let (x, y) = (st.var(0), st.var(1));
        let ga = st.app(g, vec![a]);
        let fxy = st.app(f, vec![x, y]);
        let fxx = st.app(f, vec![x, x]);
        let fga_a = st.app(f, vec![ga, a]);
        let fa_a = st.app(f, vec![a, a]);
        let fa_b = st.app(f, vec![a, b]);
        let fyy = st.app(f, vec![y, y]);
        let mut t = PDTree::new();
        t.insert(&st, &[fxy], 1); // f(X,Y)
        t.insert(&st, &[fxx], 2); // f(X,X)
        t.insert(&st, &[x], 3); // X
        t.insert(&st, &[ga], 4); // g(a)
        let all = |t: &mut PDTree, q: TermId| {
            let mut out = Vec::new();
            t.any_generalization(&st, &[q], &mut |it| {
                out.push(it);
                false
            });
            out.sort();
            out
        };
        assert_eq!(all(&mut t, fga_a), vec![1, 3]); // f(X,X) needs equal arguments
        assert_eq!(all(&mut t, fa_a), vec![1, 2, 3]);
        assert_eq!(all(&mut t, fa_b), vec![1, 3]);
        assert_eq!(all(&mut t, fyy), vec![1, 2, 3]); // query variables are constants
        assert_eq!(all(&mut t, fxy), vec![1, 3]);
        let fxa = st.app(f, vec![x, a]);
        // three occurrences of one variable: h(X,X,X) against h(a,a,b)
        let h3 = st.sym("h3", 3, false);
        let hxxx = st.app(h3, vec![x, x, x]);
        let haab = st.app(h3, vec![a, a, b]);
        let haaa = st.app(h3, vec![a, a, a]);
        let inst = |t: &PDTree, q: TermId| {
            let mut out = Vec::new();
            t.instances(&st, &[q], &mut out);
            out.sort();
            out
        };
        let mut u = PDTree::new();
        u.insert(&st, &[fga_a], 1); // f(g(a),a)
        u.insert(&st, &[fa_a], 2); // f(a,a)
        u.insert(&st, &[fa_b], 3); // f(a,b)
        u.insert(&st, &[fyy], 4); // f(Y,Y)
        u.insert(&st, &[fxy], 5); // f(X,Y)
        u.insert(&st, &[ga], 6); // g(a)
        assert_eq!(inst(&u, fxy), vec![1, 2, 3, 4, 5]);
        assert_eq!(inst(&u, fxx), vec![2, 4]); // equal arguments only
        assert_eq!(inst(&u, fa_a), vec![2]);
        assert_eq!(inst(&u, x), vec![1, 2, 3, 4, 5, 6]);
        assert_eq!(inst(&u, fxa), vec![1, 2]);
        let mut w = PDTree::new();
        w.insert(&st, &[haab], 1);
        w.insert(&st, &[haaa], 2);
        assert_eq!(inst(&w, hxxx), vec![2]);
    }

    /// Random terms over f/2, g/1, a, b and three variables: both
    /// retrievals agree with matching term by term, while inserts split
    /// the compressed tails.
    #[test]
    fn agrees_with_matching() {
        use std::collections::HashMap;
        let mut st = Store::new();
        let f = st.sym("f", 2, false);
        let g = st.sym("g", 1, false);
        let a0 = st.sym("a", 0, false);
        let b0 = st.sym("b", 0, false);
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut next = move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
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
        // does `p` (its variables bound in `b`) match onto `t` (whose
        // variables are constants)?
        fn mat(st: &Store, p: TermId, t: TermId, b: &mut HashMap<u32, TermId>) -> bool {
            match &st.terms[p as usize].node {
                TermNode::Var(v) => *b.entry(*v).or_insert(t) == t,
                TermNode::App(pf, ps) => match &st.terms[t as usize].node {
                    TermNode::App(tf, ts) if tf == pf => {
                        ps.iter().zip(ts.iter()).all(|(&x, &y)| mat(st, x, y, b))
                    }
                    _ => false,
                },
            }
        }
        let lists = |st: &Store, p: &[TermId], t: &[TermId]| {
            let mut b = HashMap::new();
            p.iter().zip(t.iter()).all(|(&x, &y)| mat(st, x, y, &mut b))
        };
        let syms = (f, g, a0, b0);
        let stored: Vec<Vec<TermId>> =
            (0..300).map(|_| (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect()).collect();
        let mut t = PDTree::new();
        for (i, s) in stored.iter().enumerate() {
            t.insert(&st, s, i as u32);
        }
        let (mut gens, mut insts) = (0, 0);
        for _ in 0..300 {
            let q: Vec<TermId> = (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect();
            let mut want: Vec<u32> =
                (0..stored.len() as u32).filter(|&i| lists(&st, &stored[i as usize], &q)).collect();
            let mut got = Vec::new();
            t.any_generalization(&st, &q, &mut |it| {
                got.push(it);
                false
            });
            got.sort();
            want.sort();
            assert_eq!(got, want, "generalizations");
            gens += got.len();
            let mut want: Vec<u32> =
                (0..stored.len() as u32).filter(|&i| lists(&st, &q, &stored[i as usize])).collect();
            let mut got = Vec::new();
            t.instances(&st, &q, &mut got);
            got.sort();
            want.sort();
            assert_eq!(got, want, "instances");
            insts += got.len();
        }
        assert!(gens >= 50 && insts >= 50, "too few matches to test: {gens}, {insts}");
    }
}
