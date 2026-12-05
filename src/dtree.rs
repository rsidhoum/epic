//! Discrimination tree for retrieving generalizations: the stored argument
//! lists that may match onto a query. Terms are flattened in preorder and
//! every variable is the same key `*`, so a candidate is exact except for
//! repeated variables, which the caller checks by matching.

use crate::store::{Store, TermId, TermNode};

const STAR: u32 = u32::MAX;
const NONE: u32 = u32::MAX;

#[derive(Default)]
struct Node {
    /// The child for a variable, or `NONE`.
    star: u32,
    /// Children for function symbols, sorted by symbol.
    keys: Vec<u32>,
    kids: Vec<u32>,
    items: Vec<u32>,
}

impl Node {
    fn new() -> Self {
        Node { star: NONE, ..Default::default() }
    }
}

pub struct DTree {
    nodes: Vec<Node>,
    flat: Vec<u32>,
    skip: Vec<u32>,
    stack: Vec<(u32, u32)>,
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

fn walk_by(
    st: &Store,
    t: TermId,
    b: u8,
    deref: &dyn Fn(TermId, u8) -> (TermId, u8),
    flat: &mut Vec<u32>,
    skip: &mut Vec<u32>,
) {
    let (t, b) = deref(t, b);
    let i = flat.len();
    flat.push(STAR);
    skip.push(0);
    if let TermNode::App(f, xs) = &st.terms[t as usize].node {
        flat[i] = *f;
        for &x in xs.iter() {
            walk_by(st, x, b, deref, flat, skip);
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
        let mut n = 0usize;
        for k in 0..self.flat.len() {
            let key = self.flat[k];
            let next = if key == STAR {
                self.nodes[n].star
            } else {
                match self.nodes[n].keys.binary_search(&key) {
                    Ok(i) => self.nodes[n].kids[i],
                    Err(_) => NONE,
                }
            };
            n = if next != NONE {
                next as usize
            } else {
                let id = self.nodes.len() as u32;
                self.nodes.push(Node::new());
                let node = &mut self.nodes[n];
                if key == STAR {
                    node.star = id;
                } else {
                    let i = node.keys.binary_search(&key).unwrap_err();
                    node.keys.insert(i, key);
                    node.kids.insert(i, id);
                }
                id as usize
            };
        }
        self.nodes[n].items.push(item);
    }

    /// `generalizations` of `args` (variables of bank `bank`) under a
    /// substitution, given as `deref`, which follows bound variables.
    pub fn generalizations_by(
        &mut self,
        st: &Store,
        args: &[TermId],
        bank: u8,
        deref: &dyn Fn(TermId, u8) -> (TermId, u8),
        out: &mut Vec<u32>,
    ) {
        self.flat.clear();
        self.skip.clear();
        for &a in args {
            walk_by(st, a, bank, deref, &mut self.flat, &mut self.skip);
        }
        self.retrieve(out);
    }

    /// The items stored under argument lists that may be more general than
    /// `args` (each one at most once).
    pub fn generalizations(&mut self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        self.flatten(st, args);
        self.retrieve(out);
    }

    fn retrieve(&mut self, out: &mut Vec<u32>) {
        self.stack.clear();
        self.stack.push((0, 0));
        let len = self.flat.len() as u32;
        while let Some((n, i)) = self.stack.pop() {
            let node = &self.nodes[n as usize];
            if i == len {
                out.extend_from_slice(&node.items);
                continue;
            }
            if node.star != NONE {
                self.stack.push((node.star, self.skip[i as usize]));
            }
            let q = self.flat[i as usize];
            if q != STAR {
                if let Ok(k) = node.keys.binary_search(&q) {
                    self.stack.push((node.kids[k], i + 1));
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
}
