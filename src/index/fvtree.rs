//! Feature vector index, for subsumption (after S. Schulz, "Simple and
//! Efficient Clause Subsumption with Feature Vector Indexing", 2013; E and
//! iProver use it). The features of a clause are numbers that never fall
//! from a clause to the clauses it subsumes, such as its number of literals
//! or the occurrences of a symbol in it; the caller chooses them. So the
//! clauses that may subsume a query are those whose vector is at most the
//! query's in every feature.
//!
//! The vectors are kept in a trie. A vector is sparse: its non-zero
//! features in increasing order, each with its value (at most 255); a
//! feature it lacks is 0. The children of a node are keyed by feature and
//! value, sorted, so that those of one feature are neighbours; an item sits
//! at the node where its vector ends. A node without children keeps the
//! rest of its items' vector itself (its tail), until another vector
//! parts from it there: most of a vector is shared with no other, and a
//! walk compares a tail in one go where it would follow a chain of nodes.

pub struct FvTree {
    nodes: Vec<Node>,
    /// In debug builds, every vector stored with its item: each walk is
    /// checked against a scan of them.
    #[cfg(debug_assertions)]
    all: Vec<(Vec<(u16, u8)>, u32)>,
}

#[derive(Default)]
struct Node {
    /// The children by `key(feature, value)`, sorted.
    kids: Vec<(u32, u32)>,
    /// The items whose vector ends here, after `tail`.
    items: Vec<u32>,
    /// The rest of the vector of `items`, for a node without children.
    tail: Vec<(u16, u8)>,
}

fn key(feature: u16, value: u8) -> u32 {
    u32::from(feature) << 8 | u32::from(value)
}

fn feature(key: u32) -> u16 {
    (key >> 8) as u16
}

fn value(key: u32) -> u8 {
    key as u8
}

impl Default for FvTree {
    fn default() -> Self {
        Self::new()
    }
}

impl FvTree {
    pub fn new() -> Self {
        FvTree {
            nodes: vec![Node::default()],
            #[cfg(debug_assertions)]
            all: Vec::new(),
        }
    }

    pub fn clear(&mut self) {
        self.nodes.clear();
        self.nodes.push(Node::default());
        #[cfg(debug_assertions)]
        self.all.clear();
    }

    /// Stores `item` under the sparse vector `v` (features increasing,
    /// values above 0).
    pub fn insert(&mut self, v: &[(u16, u8)], item: u32) {
        debug_assert!(v.windows(2).all(|w| w[0].0 < w[1].0) && v.iter().all(|&(_, x)| x > 0));
        let (mut n, mut i) = (0, 0);
        loop {
            let next = self.nodes.len();
            let node = &mut self.nodes[n];
            let mut below = None;
            if !node.tail.is_empty() && node.tail != v[i..] {
                // another vector parts from the tail here: the tail goes
                // one node down, with its items
                let (rest, items) = (node.tail.split_off(1), std::mem::take(&mut node.items));
                let (f, x) = node.tail.pop().unwrap();
                node.kids.push((key(f, x), next as u32));
                below = Some(Node { kids: Vec::new(), items, tail: rest });
            } else if node.tail == v[i..] {
                node.items.push(item);
                break;
            } else if node.kids.is_empty() && node.items.is_empty() {
                node.tail = v[i..].to_vec();
                node.items.push(item);
                break;
            } else {
                let k = key(v[i].0, v[i].1);
                n = match node.kids.binary_search_by_key(&k, |&(k, _)| k) {
                    Ok(j) => node.kids[j].1 as usize,
                    Err(j) => {
                        node.kids.insert(j, (k, next as u32));
                        below = Some(Node::default());
                        next
                    }
                };
                i += 1;
            }
            self.nodes.extend(below);
        }
        #[cfg(debug_assertions)]
        self.all.push((v.to_vec(), item));
    }

    /// Calls `f` on the items whose vector is at most `q` in every feature,
    /// until `f` says true; whether it did. `q` is dense (a feature past
    /// its end is 0); `nz` are the features where it is not 0, increasing.
    pub fn any_leq(&self, q: &[u8], nz: &[u16], f: &mut impl FnMut(u32) -> bool) -> bool {
        debug_assert!(nz.windows(2).all(|w| w[0] < w[1]));
        debug_assert!((0..q.len()).all(|g| (q[g] != 0) == nz.contains(&(g as u16))));
        #[cfg(debug_assertions)]
        let mut seen = Vec::new();
        #[cfg(debug_assertions)]
        let f = &mut |item| {
            seen.push(item);
            f(item)
        };
        let found = self.leq(0, q, nz, 0, f);
        #[cfg(debug_assertions)]
        {
            let below =
                |v: &[(u16, u8)]| v.iter().all(|&(g, x)| x <= q.get(g as usize).copied().unwrap_or(0));
            let mut want: Vec<u32> = self.all.iter().filter(|e| below(&e.0)).map(|e| e.1).collect();
            want.sort_unstable();
            if found {
                assert!(
                    seen.iter().all(|i| want.binary_search(i).is_ok()),
                    "any_leq: an item above the query"
                );
            } else {
                seen.sort_unstable();
                assert_eq!(seen, want, "any_leq: not the items below the query");
            }
        }
        found
    }

    /// The walk of `any_leq` below node `n`, reached by a feature below
    /// `nz[p]`.
    fn leq(&self, n: usize, q: &[u8], nz: &[u16], p: usize, f: &mut impl FnMut(u32) -> bool) -> bool {
        let node = &self.nodes[n];
        let at_most = |&(g, x): &(u16, u8)| x <= q.get(g as usize).copied().unwrap_or(0);
        if node.tail.iter().all(at_most) && node.items.iter().any(|&i| f(i)) {
            return true;
        }
        // only children by a feature of the query may be at most the query
        let (kids, rest) = (&node.kids, &nz[p..]);
        if kids.is_empty() || rest.is_empty() {
            return false;
        }
        let bits = (usize::BITS - kids.len().leading_zeros()) as usize;
        if rest.len() * bits < kids.len() {
            // a wide node: look up the query's features
            let mut lo = 0;
            for (j, &g) in rest.iter().enumerate() {
                lo += kids[lo..].partition_point(|&(k, _)| k < key(g, 1));
                let top = key(g, q[g as usize]);
                for &(_, c) in kids[lo..].iter().take_while(|&&(k, _)| k <= top) {
                    if self.leq(c as usize, q, nz, p + j + 1, f) {
                        return true;
                    }
                }
            }
        } else {
            let mut j = p;
            for &(k, c) in kids {
                let g = feature(k);
                if value(k) > q.get(g as usize).copied().unwrap_or(0) {
                    continue;
                }
                // `g` is a feature of the query, as `q[g]` is not 0
                while nz[j] < g {
                    j += 1;
                }
                if self.leq(c as usize, q, nz, j + 1, f) {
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

    /// A small xorshift, as in the tests of `pdtree`.
    fn rng(mut seed: u64) -> impl FnMut(u64) -> u64 {
        move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        }
    }

    /// A sparse vector: each feature below `features` with odds 1 in
    /// `odds`; values small, or 255.
    fn random_vector(next: &mut impl FnMut(u64) -> u64, features: u64, odds: u64) -> Vec<(u16, u8)> {
        let mut v = Vec::new();
        for g in 0..features {
            if next(odds) == 0 {
                let x = if next(10) == 0 { 255 } else { 1 + next(4) as u8 };
                v.push((g as u16, x));
            }
        }
        v
    }

    fn dense(v: &[(u16, u8)], n: usize) -> Vec<u8> {
        let mut q = vec![0; n];
        for &(g, x) in v {
            q[g as usize] = x;
        }
        q
    }

    fn leq(v: &[(u16, u8)], q: &[u8]) -> bool {
        v.iter().all(|&(g, x)| x <= q[g as usize])
    }

    /// Random vectors against a scan: `any_leq`, every item and stopping
    /// at the first; sparse queries make wide nodes, dense ones narrow
    /// nodes.
    #[test]
    fn agrees_with_a_scan() {
        const N: usize = 40;
        let mut next = rng(0x9e3779b97f4a7c15);
        let stored: Vec<Vec<(u16, u8)>> = (0..400).map(|_| random_vector(&mut next, N as u64, 8)).collect();
        let mut t = FvTree::new();
        for (i, v) in stored.iter().enumerate() {
            t.insert(v, i as u32);
        }
        let mut below = 0;
        for round in 0..400 {
            let odds = [1, 2, 3, 6][round % 4];
            let mut qv = random_vector(&mut next, N as u64, odds);
            for e in qv.iter_mut() {
                e.1 = e.1.saturating_mul(3);
            }
            let q = dense(&qv, N);
            let nz: Vec<u16> = qv.iter().map(|e| e.0).collect();
            let want: Vec<u32> = (0..stored.len() as u32).filter(|&i| leq(&stored[i as usize], &q)).collect();
            let mut got = Vec::new();
            assert!(!t.any_leq(&q, &nz, &mut |i| {
                got.push(i);
                false
            }));
            got.sort_unstable();
            assert_eq!(got, want, "any_leq");
            below += got.len();
            // stopping at the first
            let mut calls = 0;
            let found = t.any_leq(&q, &nz, &mut |_| {
                calls += 1;
                true
            });
            assert_eq!(found, !want.is_empty());
            assert_eq!(calls, found as usize);
        }
        assert!(below >= 500, "too few items found to test: {below}");
    }

    #[test]
    fn empty_and_twice() {
        let mut t = FvTree::new();
        let q = [3, 1, 0, 2];
        let nz = [0, 1, 3];
        assert!(!t.any_leq(&q, &nz, &mut |_| true));
        // one item twice under one vector, one above the query, and one
        // of no feature at all, which is below any query
        t.insert(&[(0, 2), (3, 2)], 7);
        t.insert(&[(0, 2), (3, 2)], 7);
        t.insert(&[(0, 2), (2, 1)], 8);
        t.insert(&[], 9);
        let mut got = Vec::new();
        t.any_leq(&q, &nz, &mut |i| {
            got.push(i);
            false
        });
        assert_eq!(got, vec![9, 7, 7]);
        assert!(!t.any_leq(&[0, 0, 0, 0], &[], &mut |i| i != 9));
        t.clear();
        assert!(!t.any_leq(&q, &nz, &mut |_| true));
    }
}
