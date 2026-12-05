//! Perfect discrimination tree for retrieving generalizations: as in
//! `dtree`, argument lists are flattened in preorder, but each variable of
//! a stored list keeps its identity (numbered in order of first
//! occurrence), and retrieval checks that a repeated variable meets equal
//! subterms of the query. Every item found is a generalization of the
//! query, with no matching left to the caller. Instances are retrieved
//! too: a variable of the query skips one stored term, and a repeated one
//! must meet the same keys again.

use crate::store::{Store, TermId, TermNode};

const STAR: u32 = u32::MAX;
const NONE: u32 = u32::MAX;
/// The key of variable `k` of a stored list is `VAR | k`.
const VAR: u32 = 1 << 31;

#[derive(Default)]
struct Node {
    /// Children for variables: (variable number, child).
    vars: Vec<(u32, u32)>,
    /// Children for function symbols, sorted by symbol.
    keys: Vec<u32>,
    kids: Vec<u32>,
    items: Vec<u32>,
}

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

impl PDTree {
    pub fn new() -> Self {
        PDTree { nodes: vec![Node::default()], flat: Vec::new(), vid: Vec::new(), skip: Vec::new(), bind: Vec::new() }
    }

    pub fn insert(&mut self, st: &Store, args: &[TermId], item: u32) {
        let mut keys = Vec::new();
        let mut vmap = Vec::new();
        for &a in args {
            pattern(st, a, &mut keys, &mut vmap);
        }
        let mut n = 0usize;
        for &key in &keys {
            let next = if key & VAR != 0 {
                self.nodes[n].vars.iter().find(|&&(k, _)| k == key & !VAR).map(|&(_, c)| c)
            } else {
                self.nodes[n].keys.binary_search(&key).ok().map(|i| self.nodes[n].kids[i])
            };
            n = match next {
                Some(c) => c as usize,
                None => {
                    let id = self.nodes.len() as u32;
                    self.nodes.push(Node::default());
                    let node = &mut self.nodes[n];
                    if key & VAR != 0 {
                        node.vars.push((key & !VAR, id));
                    } else {
                        let i = node.keys.binary_search(&key).unwrap_err();
                        node.keys.insert(i, key);
                        node.kids.insert(i, id);
                    }
                    id as usize
                }
            };
        }
        self.nodes[n].items.push(item);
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
        self.go(0, 0, found)
    }

    /// `any_generalization_by` of `args` as they are.
    pub fn any_generalization(&mut self, st: &Store, args: &[TermId], found: &mut dyn FnMut(u32) -> bool) -> bool {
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
        self.inst(st, 0, &q, 0, &mut qbind, &mut Vec::new(), out);
    }

    /// The query from position `i` on, at node `n`. A query variable is
    /// bound to the keys of a stored term, kept in `buf` (start, length):
    /// the keys of the terms skipped so far, a stack.
    #[allow(clippy::too_many_arguments)]
    fn inst(
        &self,
        st: &Store,
        n: u32,
        q: &[u32],
        i: usize,
        qbind: &mut Vec<Option<(u32, u32)>>,
        buf: &mut Vec<u32>,
        out: &mut Vec<u32>,
    ) {
        let node = &self.nodes[n as usize];
        if i == q.len() {
            out.extend_from_slice(&node.items);
            return;
        }
        let key = q[i];
        if key & VAR == 0 {
            // a symbol of the query: the same symbol stored (a stored
            // variable here would be more general)
            if let Ok(x) = node.keys.binary_search(&key) {
                self.inst(st, node.kids[x], q, i + 1, qbind, buf, out);
            }
            return;
        }
        let k = (key & !VAR) as usize;
        if let Some((s, l)) = qbind[k] {
            // a repeated variable: the keys of its first term again
            if let Some(m) = self.follow(n, &buf[s as usize..(s + l) as usize]) {
                self.inst(st, m, q, i + 1, qbind, buf, out);
            }
        } else {
            // its first occurrence: any one stored term
            let start = buf.len() as u32;
            self.skip(st, n, 1, (start, k), q, i, qbind, buf, out);
            qbind[k] = None;
        }
    }

    /// `need` stored terms below `n`, their keys pushed on `buf`; then
    /// query variable `var.1` stands for the keys from `var.0` on, and the
    /// query goes on after position `i`.
    #[allow(clippy::too_many_arguments)]
    fn skip(
        &self,
        st: &Store,
        n: u32,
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
            self.inst(st, n, q, i + 1, qbind, buf, out);
            return;
        }
        let node = &self.nodes[n as usize];
        for &(k, child) in &node.vars {
            buf.push(VAR | k);
            self.skip(st, child, need - 1, var, q, i, qbind, buf, out);
            buf.pop();
        }
        for (x, &f) in node.keys.iter().enumerate() {
            buf.push(f);
            self.skip(st, node.kids[x], need - 1 + st.syms[f as usize].arity as usize, var, q, i, qbind, buf, out);
            buf.pop();
        }
    }

    /// The node reached from `n` by the keys `seq`, if any.
    fn follow(&self, mut n: u32, seq: &[u32]) -> Option<u32> {
        for &key in seq {
            let node = &self.nodes[n as usize];
            n = if key & VAR != 0 {
                node.vars.iter().find(|&&(k, _)| k == key & !VAR).map(|&(_, c)| c)?
            } else {
                node.kids[node.keys.binary_search(&key).ok()?]
            };
        }
        Some(n)
    }

    /// Are the query subterms at positions `i` and `j` equal?
    fn same(&self, i: u32, j: u32) -> bool {
        let (i, j) = (i as usize, j as usize);
        let (ei, ej) = (self.skip[i] as usize, self.skip[j] as usize);
        ei - i == ej - j && self.flat[i..ei] == self.flat[j..ej] && self.vid[i..ei] == self.vid[j..ej]
    }

    fn go(&mut self, n: u32, i: u32, found: &mut dyn FnMut(u32) -> bool) -> bool {
        let node = &self.nodes[n as usize];
        if i as usize == self.flat.len() {
            return node.items.iter().any(|&it| found(it));
        }
        for vi in 0..self.nodes[n as usize].vars.len() {
            let (k, child) = self.nodes[n as usize].vars[vi];
            let k = k as usize;
            if self.bind.len() <= k {
                self.bind.resize(k + 1, NONE);
            }
            let next = self.skip[i as usize];
            if self.bind[k] == NONE {
                self.bind[k] = i;
                let hit = self.go(child, next, found);
                self.bind[k] = NONE;
                if hit {
                    return true;
                }
            } else if self.same(self.bind[k], i) && self.go(child, next, found) {
                return true;
            }
        }
        let q = self.flat[i as usize];
        if q != STAR {
            let node = &self.nodes[n as usize];
            if let Ok(x) = node.keys.binary_search(&q) {
                let child = node.kids[x];
                if self.go(child, i + 1, found) {
                    return true;
                }
            }
        }
        false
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
}
