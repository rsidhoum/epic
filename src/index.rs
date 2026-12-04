//! Fingerprint indexing (after S. Schulz, "Fingerprint Indexing for
//! Paramodulation and Rewriting", IJCAR 2012), used to find the literals
//! that may unify with a new one.
//!
//! The fingerprint of an atom samples a fixed list of positions below its
//! arguments. At each position it records the symbol found there, or that
//! there is a variable (`VAR`), that the position lies below a variable
//! (`BELOW`), or that it does not exist (`NONE`, under a symbol of smaller
//! arity). Two atoms whose fingerprints are incompatible at some position
//! cannot unify. The index is a trie over fingerprints, and a query only
//! descends into compatible branches.

use crate::store::{Store, TermId, TermNode};

/// Positions sampled: argument index, then child indices.
const POSITIONS: [&[usize]; 12] = [
    &[0],
    &[1],
    &[2],
    &[0, 0],
    &[0, 1],
    &[1, 0],
    &[1, 1],
    &[2, 0],
    &[0, 0, 0],
    &[1, 0, 0],
    &[1, 1, 0],
    &[1, 1, 1],
];

pub const LEN: usize = POSITIONS.len();
pub type Fingerprint = [u32; LEN];

const VAR: u32 = u32::MAX;
const BELOW: u32 = u32::MAX - 1;
const NONE: u32 = u32::MAX - 2;

pub fn fingerprint(st: &Store, args: &[TermId]) -> Fingerprint {
    let mut fp = [NONE; LEN];
    for (k, path) in POSITIONS.iter().enumerate() {
        fp[k] = feature(st, args, path);
    }
    fp
}

fn feature(st: &Store, args: &[TermId], path: &[usize]) -> u32 {
    let Some(&first) = args.get(path[0]) else { return NONE };
    let mut t = first;
    for &j in &path[1..] {
        match &st.terms[t as usize].node {
            TermNode::Var(_) => return BELOW,
            TermNode::App(_, xs) => match xs.get(j) {
                Some(&x) => t = x,
                None => return NONE,
            },
        }
    }
    match &st.terms[t as usize].node {
        TermNode::Var(_) => VAR,
        TermNode::App(f, _) => *f,
    }
}

/// The fingerprint of the arguments of a function-free atom at the given
/// argument positions (at most `LEN`), for atoms too wide for `fingerprint`,
/// which only looks at the first three arguments.
pub fn fingerprint_flat(st: &Store, args: &[TermId], positions: &[u32]) -> Fingerprint {
    let mut fp = [NONE; LEN];
    for (k, &p) in positions.iter().take(LEN).enumerate() {
        fp[k] = feature(st, args, &[p as usize]);
    }
    fp
}

/// The fingerprint of `args` (variables of bank `bank`) under a
/// substitution, given as `deref`, which follows bound variables.
pub fn fingerprint_by(st: &Store, args: &[TermId], bank: u8, deref: &dyn Fn(TermId, u8) -> (TermId, u8)) -> Fingerprint {
    let mut fp = [NONE; LEN];
    'pos: for (k, path) in POSITIONS.iter().enumerate() {
        let Some(&first) = args.get(path[0]) else { continue };
        let (mut t, mut b) = deref(first, bank);
        for &j in &path[1..] {
            match &st.terms[t as usize].node {
                TermNode::Var(_) => {
                    fp[k] = BELOW;
                    continue 'pos;
                }
                TermNode::App(_, xs) => match xs.get(j) {
                    Some(&x) => (t, b) = deref(x, b),
                    None => continue 'pos, // NONE
                },
            }
        }
        fp[k] = match &st.terms[t as usize].node {
            TermNode::Var(_) => VAR,
            TermNode::App(f, _) => *f,
        };
    }
    fp
}

/// May two atoms with these features at one position unify?
fn compatible(x: u32, y: u32) -> bool {
    x == y
        || x == BELOW
        || y == BELOW
        || (x == VAR && y != NONE)
        || (y == VAR && x != NONE)
}

struct Node {
    keys: Vec<u32>,
    kids: Vec<u32>,
    items: Vec<u32>,
}

pub struct Index {
    nodes: Vec<Node>,
}

impl Index {
    pub fn new() -> Self {
        Index { nodes: vec![Node { keys: Vec::new(), kids: Vec::new(), items: Vec::new() }] }
    }

    pub fn insert(&mut self, fp: &Fingerprint, item: u32) {
        let mut n = 0usize;
        for &key in fp {
            n = match self.nodes[n].keys.iter().position(|&k| k == key) {
                Some(i) => self.nodes[n].kids[i] as usize,
                None => {
                    let id = self.nodes.len();
                    self.nodes.push(Node { keys: Vec::new(), kids: Vec::new(), items: Vec::new() });
                    self.nodes[n].keys.push(key);
                    self.nodes[n].kids.push(id as u32);
                    id
                }
            };
        }
        self.nodes[n].items.push(item);
    }

    /// The items whose fingerprints are compatible with `fp`, in no
    /// particular order.
    pub fn unifiable(&self, fp: &Fingerprint, out: &mut Vec<u32>) {
        let mut stack = vec![(0usize, 0usize)];
        while let Some((n, d)) = stack.pop() {
            let node = &self.nodes[n];
            if d == LEN {
                out.extend_from_slice(&node.items);
                continue;
            }
            for (&k, &kid) in node.keys.iter().zip(node.kids.iter()) {
                if compatible(fp[d], k) {
                    stack.push((kid as usize, d + 1));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compatibility_rules() {
        let (f, g) = (3, 4);
        assert!(compatible(f, f));
        assert!(!compatible(f, g));
        assert!(compatible(f, VAR) && compatible(VAR, f));
        assert!(compatible(f, BELOW) && compatible(BELOW, NONE));
        assert!(!compatible(f, NONE) && !compatible(NONE, f));
        assert!(!compatible(VAR, NONE) && !compatible(NONE, VAR));
        assert!(compatible(NONE, NONE) && compatible(VAR, VAR));
    }

    #[test]
    fn index_filters_by_deep_symbols() {
        let mut st = Store::new();
        let h = st.sym("h", 1, false);
        let k = st.sym("k", 1, false);
        let a0 = st.sym("a", 0, false);
        let a = st.app(a0, vec![]);
        let x = st.var(0);
        let ha = st.app(h, vec![a]);
        let ka = st.app(k, vec![a]);
        let hx = st.app(h, vec![x]);
        let mut idx = Index::new();
        idx.insert(&fingerprint(&st, &[ha]), 1);
        idx.insert(&fingerprint(&st, &[ka]), 2);
        idx.insert(&fingerprint(&st, &[x]), 3);
        let mut out = Vec::new();
        idx.unifiable(&fingerprint(&st, &[hx]), &mut out);
        out.sort();
        assert_eq!(out, vec![1, 3]);
        out.clear();
        idx.unifiable(&fingerprint(&st, &[a]), &mut out);
        assert_eq!(out, vec![3]);
    }
}
