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
//!
//! A query of generalizations larger than `LARGE` as a tree may be a small
//! dag whose subterms repeat each other, as the parameters of nested
//! epsilon terms do, with a flattening far too long to write: it is read
//! as the retrieval goes (`PDTree::read`), with the same result. A query
//! of instances that large is flattened only if a stored list is as long
//! as its flattening: no other can be an instance of it.
//!
//! A tree made `with_large` keeps a stored list larger than its bound as
//! a tree beside it, in a side list, not flattened: such a list may be a
//! small dag too. A query gets the items of the tree first, then those of the
//! side list in the order they came, each matched exactly, so that every
//! item found is still a generalization or an instance of the query.

use crate::store::{Store, TermId, TermNode};
use crate::subsume::{match_term, undo};
use crate::under::LARGE;
use rustc_hash::FxHashSet;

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
    /// The most keys of a stored list.
    longest: usize,
    /// Stored lists larger than this as trees are kept beside the tree, in
    /// `side`, in the order they came: each with its number of variables
    /// (one more than the largest) and its item.
    large: u32,
    side: Vec<(Box<[TermId]>, u32, u32)>,
}

/// The size of the terms `args` as trees (saturating).
fn list_size(st: &Store, args: &[TermId]) -> u32 {
    args.iter().fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size))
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

/// Flatten the query term `t` of bank `b` under `deref`. Past `LARGE`
/// positions the walk stops soon after, and leaves the flattening
/// unfinished: the query is then read instead.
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
                if flat.len() > LARGE as usize {
                    break;
                }
                walk_by(st, x, b, deref, flat, vid, skip);
            }
        }
    }
    skip[i] = flat.len() as u32;
}

/// The substitution that changes nothing.
fn as_is(t: TermId, b: u8) -> (TermId, u8) {
    (t, b)
}

/// Are the query subterms `x` and `y` equal under `deref`, as their
/// flattenings would be? A variable stands for itself in its bank. The
/// pairs of applications found equal are kept in `equal`, so that two
/// small dags that are huge trees are compared once per pair of shared
/// subterms.
fn equal_under(
    st: &Store,
    deref: &dyn Fn(TermId, u8) -> (TermId, u8),
    x: (TermId, u8),
    y: (TermId, u8),
    equal: &mut FxHashSet<((TermId, u8), (TermId, u8))>,
) -> bool {
    let (x, y) = (deref(x.0, x.1), deref(y.0, y.1));
    let (ix, iy) = (&st.terms[x.0 as usize], &st.terms[y.0 as usize]);
    if x.0 == y.0 && (x.1 == y.1 || ix.ground) {
        return true;
    }
    let (TermNode::App(f, xs), TermNode::App(g, ys)) = (&ix.node, &iy.node) else {
        return false;
    };
    if f != g || ix.ground && iy.ground {
        return false; // distinct ground terms, or symbol clash
    }
    if equal.contains(&(x, y)) {
        return true;
    }
    let same = xs.iter().zip(ys.iter()).all(|(&s, &t)| equal_under(st, deref, (s, x.1), (t, y.1), equal));
    if same {
        equal.insert((x, y));
    }
    same
}

/// Does the stored term `p` match onto the query subterm `t` (with its
/// bank) under `deref`, as the tree would find it? A variable of `p` binds
/// in `bind` to a query subterm, and meets the next ones by `equal_under`.
/// Within one match the bindings only grow, and the first failure ends
/// it, so a pair (pattern, subterm) matched once would match again binding
/// nothing: `done` keeps them, and they are not walked again.
fn match_under(
    st: &Store,
    deref: &dyn Fn(TermId, u8) -> (TermId, u8),
    p: TermId,
    t: (TermId, u8),
    bind: &mut [Option<(TermId, u8)>],
    done: &mut FxHashSet<(TermId, (TermId, u8))>,
    equal: &mut FxHashSet<((TermId, u8), (TermId, u8))>,
) -> bool {
    let info = &st.terms[p as usize];
    if info.ground {
        return equal_under(st, deref, (p, 0), t, equal);
    }
    let t = deref(t.0, t.1);
    match &info.node {
        TermNode::Var(v) => match bind[*v as usize] {
            Some(s) => equal_under(st, deref, s, t, equal),
            None => {
                bind[*v as usize] = Some(t);
                true
            }
        },
        TermNode::App(f, ps) => {
            let TermNode::App(g, ts) = &st.terms[t.0 as usize].node else {
                return false;
            };
            if f != g {
                return false;
            }
            if done.contains(&(p, t)) {
                return true;
            }
            let matched = ps
                .iter()
                .zip(ts.iter())
                .all(|(&x, &y)| match_under(st, deref, x, (y, t.1), bind, done, equal));
            if matched {
                done.insert((p, t));
            }
            matched
        }
    }
}

/// The argument list of the query itself in a position of `Reading`.
const ROOT: TermId = u32::MAX;

/// A position in a query that is read: the argument lists being read, each
/// as the term whose arguments they are (`ROOT` for the query), its bank,
/// and its next argument. A list read to its end is dropped at once, so the
/// next subterm is the one of the last list, and the query is read to its
/// end when no list is left.
type Frames = Vec<(TermId, u8, u32)>;

/// A query read as the retrieval goes (`PDTree::read`), and the variables
/// of the stored list being followed.
struct Reading<'a> {
    st: &'a Store,
    args: &'a [TermId],
    /// The substitution, if any: without one, the query subterms that a
    /// repeated variable meets are equal if and only if they are the same
    /// term (they are hash-consed, and all of the query's bank).
    deref: Option<&'a dyn Fn(TermId, u8) -> (TermId, u8)>,
    /// Per variable of the stored list: the query subterm it stands for;
    /// and the variables bound, in order.
    bound: Vec<Option<(TermId, u8)>>,
    trail: Vec<u32>,
    equal: FxHashSet<((TermId, u8), (TermId, u8))>,
}

impl Reading<'_> {
    fn list(&self, t: TermId) -> &[TermId] {
        if t == ROOT { self.args } else { self.st.args(t) }
    }

    /// The next subterm at `pos` (not at the end), under the substitution.
    fn next(&self, pos: &Frames) -> (TermId, u8) {
        let &(t, b, i) = pos.last().unwrap();
        let x = self.list(t)[i as usize];
        match self.deref {
            Some(deref) => deref(x, b),
            None => (x, b),
        }
    }

    /// Past the next subterm.
    fn pass(&self, pos: &mut Frames) {
        let (t, _, i) = pos.last_mut().unwrap();
        *i += 1;
        if *i as usize == self.list(*t).len() {
            pos.pop();
        }
    }

    /// Into the next subterm `t` of bank `b`, an application: its arguments
    /// come next.
    fn enter(&self, pos: &mut Frames, (t, b): (TermId, u8)) {
        self.pass(pos);
        if !self.st.args(t).is_empty() {
            pos.push((t, b, 0));
        }
    }

    /// The stored key `key` against the next subterm at `pos` (not at the
    /// end), as `go_key`; on success, `pos` moves past what the key stands
    /// for.
    fn key(&mut self, key: u32, pos: &mut Frames) -> bool {
        let (t, b) = self.next(pos);
        if key & VAR == 0 {
            if !matches!(&self.st.terms[t as usize].node, TermNode::App(f, _) if *f == key) {
                return false;
            }
            self.enter(pos, (t, b));
            return true;
        }
        let k = (key & !VAR) as usize;
        if self.bound.len() <= k {
            self.bound.resize(k + 1, None);
        }
        match self.bound[k] {
            None => {
                self.bound[k] = Some((t, b));
                self.trail.push(k as u32);
            }
            Some(s) => {
                let same = match self.deref {
                    Some(deref) => equal_under(self.st, deref, s, (t, b), &mut self.equal),
                    None => s.0 == t,
                };
                if !same {
                    return false;
                }
            }
        }
        self.pass(pos);
        true
    }

    /// Unbind the variables bound since the trail had length `mark`.
    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let k = self.trail.pop().unwrap();
            self.bound[k as usize] = None;
        }
    }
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
            longest: 0,
            large: u32::MAX,
            side: Vec::new(),
        }
    }

    /// A tree that keeps the stored lists larger than `large` as trees
    /// beside it (`under::index_large`). Trees are made rarely, and this is
    /// kept out of line, so that the searches that make them are compiled
    /// as they were (measured: inlined, eres ran 2% slower on p34).
    #[cold]
    #[inline(never)]
    pub fn with_large(large: u32) -> Self {
        PDTree { large, ..PDTree::new() }
    }

    pub fn insert(&mut self, st: &Store, args: &[TermId], item: u32) {
        if list_size(st, args) > self.large {
            let mut n = 0;
            args.iter().for_each(|&a| st.max_var(a, &mut n));
            self.side.push((args.into(), n, item));
            return;
        }
        let mut keys = Vec::new();
        let mut vmap = Vec::new();
        for &a in args {
            pattern(st, a, &mut keys, &mut vmap);
        }
        self.longest = self.longest.max(keys.len());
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
        self.generalization(st, args, bank, Some(deref), found)
    }

    /// `any_generalization_by` of `args` as they are.
    pub fn any_generalization(
        &mut self,
        st: &Store,
        args: &[TermId],
        found: &mut dyn FnMut(u32) -> bool,
    ) -> bool {
        self.generalization(st, args, 0, None, found)
    }

    /// `any_generalization_by`, with no substitution for `None`: the items
    /// of the tree, then those of the side list.
    fn generalization(
        &mut self,
        st: &Store,
        args: &[TermId],
        bank: u8,
        deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)>,
        found: &mut dyn FnMut(u32) -> bool,
    ) -> bool {
        self.tree_generalization(st, args, bank, deref, found)
            || !self.side.is_empty() && self.side_generalization(st, args, bank, deref, found)
    }

    /// `generalization` in the tree. The query is flattened if it has at
    /// most `LARGE` positions: as it is, its size says so; under a
    /// substitution, the flattening stops past them. Otherwise it is read.
    fn tree_generalization(
        &mut self,
        st: &Store,
        args: &[TermId],
        bank: u8,
        deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)>,
        found: &mut dyn FnMut(u32) -> bool,
    ) -> bool {
        if deref.is_none() && list_size(st, args) > LARGE {
            return self.read(st, args, bank, None, found);
        }
        self.flat.clear();
        self.vid.clear();
        self.skip.clear();
        for &a in args {
            if self.flat.len() > LARGE as usize {
                break;
            }
            walk_by(st, a, bank, deref.unwrap_or(&as_is), &mut self.flat, &mut self.vid, &mut self.skip);
        }
        if self.flat.len() > LARGE as usize {
            return self.read(st, args, bank, deref, found);
        }
        self.go((0, 0), 0, found)
    }

    /// `generalization` in the side list: each list is matched onto the
    /// query, and `found` is called on the item of each that matches, until
    /// it holds.
    #[cold]
    #[inline(never)]
    fn side_generalization(
        &self,
        st: &Store,
        args: &[TermId],
        bank: u8,
        deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)>,
        found: &mut dyn FnMut(u32) -> bool,
    ) -> bool {
        let mut equal = FxHashSet::default();
        for (list, n, item) in &self.side {
            let matched = list.len() == args.len()
                && match deref {
                    None => {
                        let (mut bind, mut trail) = (vec![None; *n as usize], Vec::new());
                        list.iter().zip(args).all(|(&p, &t)| match_term(st, p, t, &mut bind, &mut trail))
                    }
                    Some(deref) => {
                        let (mut bind, mut done) = (vec![None; *n as usize], FxHashSet::default());
                        list.iter().zip(args).all(|(&p, &t)| {
                            match_under(st, deref, p, (t, bank), &mut bind, &mut done, &mut equal)
                        })
                    }
                };
            if matched && found(*item) {
                return true;
            }
        }
        false
    }

    /// Every item stored under an instance of `args` (whose variables are
    /// numbered `0..`), into `out`.
    pub fn instances(&self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        // an instance has a key for each symbol and variable of the query
        // at least, one per position of its flattening: if no stored list
        // is that long, none is an instance
        let size = list_size(st, args);
        if size <= LARGE || size as usize <= self.longest {
            self.tree_instances(st, args, out);
        }
        if !self.side.is_empty() {
            self.side_instances(st, args, out);
        }
    }

    /// The lists of the side list onto which the query `args` matches: their
    /// items, in the order they came, into `out`.
    #[cold]
    #[inline(never)]
    fn side_instances(&self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
        let mut n = 0;
        args.iter().for_each(|&a| st.max_var(a, &mut n));
        let (mut bind, mut trail) = (vec![None; n as usize], Vec::new());
        for (list, _, item) in &self.side {
            if list.len() == args.len()
                && args.iter().zip(list.iter()).all(|(&q, &t)| match_term(st, q, t, &mut bind, &mut trail))
            {
                out.push(*item);
            }
            undo(&mut bind, &mut trail, 0);
        }
    }

    /// `instances` in the tree.
    fn tree_instances(&self, st: &Store, args: &[TermId], out: &mut Vec<u32>) {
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

    /// `go` from the root for the query `args`, read instead of flattened:
    /// a position in the query is a `Frames`, and a stored variable stands
    /// for a query subterm, not a position. The search is the same depth
    /// first search, kept on a stack of the branches still to try, so
    /// `found` gets the same items in the same order, and the search stops
    /// at the same item.
    #[cold]
    #[inline(never)]
    fn read(
        &self,
        st: &Store,
        args: &[TermId],
        bank: u8,
        deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)>,
        found: &mut dyn FnMut(u32) -> bool,
    ) -> bool {
        let mut r =
            Reading { st, args, deref, bound: Vec::new(), trail: Vec::new(), equal: FxHashSet::default() };
        let start: Frames = if args.is_empty() { Vec::new() } else { vec![(ROOT, bank, 0)] };
        // node, offset, position, length of the trail, and the stored
        // variable to read first there (or `NONE`)
        let mut todo: Vec<(u32, u32, Frames, usize, u32)> = vec![(0, 0, start, 0, NONE)];
        while let Some((n, mut o, mut pos, mark, var)) = todo.pop() {
            r.undo(mark);
            if var != NONE && !r.key(VAR | var, &mut pos) {
                continue;
            }
            let node = &self.nodes[n as usize];
            // the tail
            while (o as usize) < node.tail.len() && !pos.is_empty() && r.key(node.tail[o as usize], &mut pos)
            {
                o += 1;
            }
            if (o as usize) < node.tail.len() {
                continue;
            }
            // the branching point
            if pos.is_empty() {
                if node.items.iter().any(|&it| found(it)) {
                    return true;
                }
                continue;
            }
            // `go` tries the variables in order, then the symbol
            let (t, b) = r.next(&pos);
            if let TermNode::App(f, _) = &st.terms[t as usize].node
                && let Some(c) = node.child(*f)
            {
                let mut into = pos.clone();
                r.enter(&mut into, (t, b));
                todo.push((c, 0, into, r.trail.len(), NONE));
            }
            for &(k, c) in node.vars.iter().rev() {
                todo.push((c, 0, pos.clone(), r.trail.len(), k));
            }
        }
        false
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
    use crate::under::tests::shared_terms;
    use crate::unify::Unifier;
    use std::collections::HashMap;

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

    /// Does `p` (its variables bound in `b`) match onto `t` (whose variables
    /// are constants)?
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

    /// Does the list `p` match onto the list `t`?
    fn lists(st: &Store, p: &[TermId], t: &[TermId]) -> bool {
        let mut b = HashMap::new();
        p.iter().zip(t.iter()).all(|(&x, &y)| mat(st, x, y, &mut b))
    }

    /// A random number below its argument, from `seed` on.
    fn numbers(mut seed: u64) -> impl FnMut(u64) -> u64 {
        move |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        }
    }

    /// Random terms over f/2, g/1, a, b and three variables: both
    /// retrievals agree with matching term by term, while inserts split
    /// the compressed tails. In a tree that keeps the lists larger than 3
    /// beside it, the items of the tree come as in a tree of those lists
    /// only, then those of the side list, in the order they came.
    #[test]
    fn agrees_with_matching() {
        let mut st = Store::new();
        let f = st.sym("f", 2, false);
        let g = st.sym("g", 1, false);
        let a0 = st.sym("a", 0, false);
        let b0 = st.sym("b", 0, false);
        let mut next = numbers(0x9e3779b97f4a7c15);
        let syms = (f, g, a0, b0);
        let stored: Vec<Vec<TermId>> =
            (0..300).map(|_| (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect()).collect();
        let (mut t, mut beside, mut small) = (PDTree::new(), PDTree::with_large(3), PDTree::new());
        let large = |st: &Store, s: &[TermId]| list_size(st, s) > 3;
        for (i, s) in stored.iter().enumerate() {
            t.insert(&st, s, i as u32);
            beside.insert(&st, s, i as u32);
            if !large(&st, s) {
                small.insert(&st, s, i as u32);
            }
        }
        assert!(!small.nodes[0].kids.is_empty() && beside.side.len() >= 100);
        let (mut gens, mut insts, mut side) = (0, 0, 0);
        for _ in 0..300 {
            let q: Vec<TermId> = (0..2).map(|_| random_term(&mut st, &mut next, syms, 3)).collect();
            let mut want: Vec<u32> =
                (0..stored.len() as u32).filter(|&i| lists(&st, &stored[i as usize], &q)).collect();
            let (mut got, _) = tried(None, |found| t.any_generalization(&st, &q, found));
            got.sort();
            assert_eq!(got, want, "generalizations");
            gens += got.len();
            want.retain(|&i| large(&st, &stored[i as usize]));
            let (mut then, _) = tried(None, |found| small.any_generalization(&st, &q, found));
            side += want.len();
            then.extend(want);
            assert_eq!(tried(None, |found| beside.any_generalization(&st, &q, found)).0, then);
            let mut want: Vec<u32> =
                (0..stored.len() as u32).filter(|&i| lists(&st, &q, &stored[i as usize])).collect();
            let mut got = Vec::new();
            t.instances(&st, &q, &mut got);
            got.sort();
            assert_eq!(got, want, "instances");
            insts += got.len();
            want.retain(|&i| large(&st, &stored[i as usize]));
            let (mut then, mut got) = (Vec::new(), Vec::new());
            small.instances(&st, &q, &mut then);
            side += want.len();
            then.extend(want);
            beside.instances(&st, &q, &mut got);
            assert_eq!(got, then);
        }
        assert!(gens >= 50 && insts >= 50 && side >= 100, "too few matches to test: {gens}, {insts}, {side}");
    }

    /// The items that a search gives `found`, in order, when `found` holds
    /// at the one of index `stop`, if any; and the answer of the search.
    fn tried(
        stop: Option<usize>,
        search: impl FnOnce(&mut dyn FnMut(u32) -> bool) -> bool,
    ) -> (Vec<u32>, bool) {
        let mut seen = Vec::new();
        let hit = search(&mut |it| {
            seen.push(it);
            Some(seen.len() - 1) == stop
        });
        (seen, hit)
    }

    /// `t` with each variable `v` replaced by `sigma[v]`.
    fn subst(st: &mut Store, t: TermId, sigma: &[TermId], memo: &mut HashMap<TermId, TermId>) -> TermId {
        if st.is_ground(t) {
            return t;
        }
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let r = match st.terms[t as usize].node.clone() {
            TermNode::Var(v) => sigma[v as usize],
            TermNode::App(f, args) => {
                let args = args.iter().map(|&a| subst(st, a, sigma, memo)).collect();
                st.app(f, args)
            }
        };
        memo.insert(t, r);
        r
    }

    /// `t` with each occurrence of a variable `v` replaced by `sigma[v].0`,
    /// or, if there is one, by `sigma[v].1` at random.
    fn mixed(
        st: &mut Store,
        t: TermId,
        sigma: &[(TermId, Option<TermId>)],
        next: &mut dyn FnMut(u64) -> u64,
    ) -> TermId {
        match st.terms[t as usize].node.clone() {
            _ if st.is_ground(t) => t,
            TermNode::Var(v) => match sigma[v as usize] {
                (_, Some(y)) if next(2) == 0 => y,
                (x, _) => x,
            },
            TermNode::App(f, args) => {
                let args = args.iter().map(|&a| mixed(st, a, sigma, next)).collect();
                st.app(f, args)
            }
        }
    }

    /// Stored lists of small patterns, whose variables repeat, and of
    /// shared terms (`shared_terms`); queries of shared terms, half of them
    /// instances of stored lists. Read instead of flattened, a query gives
    /// `found` the same items in the same order, and the search stops at
    /// the same item: as it is, and under a unifier, where two different
    /// subterms of the query may be equal. The items are those of
    /// matching onto the query, or onto its instance. In a tree that keeps
    /// the lists larger than 3 beside it, the items of the tree come as in
    /// a tree of those lists only, then those of the side list.
    #[test]
    fn reading_agrees_with_flattening() {
        let mut st = Store::new();
        let pool = shared_terms(&mut st, 0x6a09e667f3bcc908, 300, 1000);
        let syms =
            (st.sym("f", 2, false), st.sym("g", 1, false), st.sym("a", 0, false), st.sym("b", 0, false));
        let mut next = numbers(0xbb67ae8584caa73b);
        let mut stored: Vec<Vec<TermId>> = Vec::new();
        for _ in 0..200 {
            let mut s = Vec::new();
            for _ in 0..2 {
                s.push(match next(4) {
                    0 => pool[next(pool.len() as u64) as usize],
                    _ => random_term(&mut st, &mut next, syms, 2),
                });
            }
            stored.push(s);
        }
        let (mut t, mut beside, mut small) = (PDTree::new(), PDTree::with_large(3), PDTree::new());
        let large = |st: &Store, s: &[TermId]| list_size(st, s) > 3;
        for (i, s) in stored.iter().enumerate() {
            t.insert(&st, s, i as u32);
            beside.insert(&st, s, i as u32);
            if !large(&st, s) {
                small.insert(&st, s, i as u32);
            }
        }
        // the unifier: variables 0 to 2 of the queries (bank 0) stand for
        // small terms of bank 1, whose variables stand for ground terms;
        // `inst` holds the ground instances of the three
        let (a, b) = (st.app(syms.2, vec![]), st.app(syms.3, vec![]));
        let (ga, fba) = (st.app(syms.1, vec![a]), st.app(syms.0, vec![b, a]));
        let ground = [a, b, ga, fba];
        let mut u = Unifier::new(4, 4);
        for (w, &g) in ground.iter().enumerate() {
            let v = st.var(w as u32);
            assert!(u.unify(&st, v, 1, g, 0));
        }
        let mut inst = Vec::new();
        for v in 0..3 {
            let p = random_term(&mut st, &mut next, syms, 2);
            let x = st.var(v);
            assert!(u.unify(&st, x, 0, p, 1));
            inst.push(subst(&mut st, p, &ground, &mut HashMap::new()));
        }
        let (mut flattened, mut items, mut stops, mut by_only, mut side) = (0, 0, 0, 0, [0, 0]);
        for _ in 0..300 {
            let mut q = Vec::new();
            if next(2) == 0 {
                // an instance of a stored list, where a variable stands for
                // a term of the pool, or at each occurrence for one of the
                // variables 0 to 2 of the query or for its instance
                let s = stored[next(stored.len() as u64) as usize].clone();
                let mut sigma = Vec::new();
                for _ in 0..4 {
                    let i = next(3) as usize;
                    sigma.push(match next(2) {
                        0 => (pool[next(pool.len() as u64) as usize], None),
                        _ => (st.var(i as u32), Some(inst[i])),
                    });
                }
                q.extend(s.iter().map(|&x| mixed(&mut st, x, &sigma, &mut next)));
            } else {
                q.extend((0..2).map(|_| pool[next(pool.len() as u64) as usize]));
            }
            let (mut names, mut memo) = (Default::default(), Default::default());
            let resolved: Vec<TermId> =
                q.iter().map(|&x| u.resolve_memo(&mut st, x, 0, &mut names, &mut memo)).collect();
            let d = |x: TermId, b: u8| u.deref(&st, x, b);
            let mut wants = Vec::new();
            for (by, inst) in [(false, &q), (true, &resolved)] {
                let want: Vec<u32> =
                    (0..stored.len() as u32).filter(|&i| lists(&st, &stored[i as usize], inst)).collect();
                wants.push(want.clone());
                let deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)> = if by { Some(&d) } else { None };
                let public = |t: &mut PDTree, found: &mut dyn FnMut(u32) -> bool| match deref {
                    Some(deref) => t.any_generalization_by(&st, &q, 0, deref, found),
                    None => t.any_generalization(&st, &q, found),
                };
                // beside a tree of the small lists, the large ones come
                // after, matched exactly
                let (mut then, _) = tried(None, |found| public(&mut small, found));
                let n = then.len();
                then.extend(want.iter().filter(|&&i| large(&st, &stored[i as usize])));
                let (got, _) = tried(None, |found| public(&mut beside, found));
                assert_eq!(got, then);
                side[by as usize] += got.len() - n;
                if !got.is_empty() {
                    let k = next(got.len() as u64) as usize;
                    let (some, hit) = tried(Some(k), |found| public(&mut beside, found));
                    assert!(hit && some == got[..=k]);
                }
                let (all, _) = tried(None, |found| public(&mut t, found));
                if t.flat.len() > LARGE as usize {
                    continue; // read by both
                }
                flattened += 1;
                let (read, _) = tried(None, |found| t.read(&st, &q, 0, deref, found));
                assert_eq!(all, read);
                let mut sorted = all.clone();
                sorted.sort();
                assert_eq!(sorted, want);
                items += all.len();
                if !all.is_empty() {
                    let k = next(all.len() as u64) as usize;
                    let (flat, hit) = tried(Some(k), |found| public(&mut t, found));
                    assert!(hit && flat == all[..=k]);
                    let (read, hit) = tried(Some(k), |found| t.read(&st, &q, 0, deref, found));
                    assert!(hit && read == all[..=k]);
                    stops += 1;
                }
            }
            by_only += (wants.len() == 2 && wants[1].iter().any(|i| !wants[0].contains(i))) as usize;
        }
        assert!(
            flattened >= 500
                && items >= 1000
                && stops >= 400
                && by_only >= 50
                && side[0] >= 50
                && side[1] >= 100,
            "too few cases: {flattened} {items} {stops} {by_only} {side:?}"
        );
    }

    /// A query of instances larger than `LARGE` as a tree is flattened only
    /// if a stored list is as long: the instances are those of matching,
    /// and a query of more than 2^40 symbols, 43 as a dag, returns at once.
    /// (On the stack of a search: `inst` follows the stored lists of more
    /// than `LARGE` keys one frame per key.)
    #[test]
    fn instances_of_large_queries() {
        let test = || {
            let mut st = Store::new();
            let (g, h) = (st.sym("g", 2, false), st.sym("h", 2, false));
            let (a, b) = (st.sym("a", 0, false), st.sym("b", 0, false));
            let (a, b) = (st.app(a, vec![]), st.app(b, vec![]));
            let (x, y) = (st.var(0), st.var(1));
            // g(d, d) n times from d
            let nest = |st: &mut Store, d: TermId, n: u32| (0..n).fold(d, |d, _| st.app(g, vec![d, d]));
            let (hab, hxy, gxy) = (st.app(h, vec![a, b]), st.app(h, vec![x, y]), st.app(g, vec![x, y]));
            // 2^17 - 1 keys stored for each of the first two
            let (dab, dxy) = (nest(&mut st, hab, 15), nest(&mut st, hxy, 15));
            assert!(st.terms[dab as usize].size > LARGE);
            let stored = [dab, dxy, hab, x, gxy];
            let mut t = PDTree::new();
            for (i, &s) in stored.iter().enumerate() {
                t.insert(&st, &[s], i as u32);
            }
            let (dxy16, dxy40) = (nest(&mut st, hxy, 16), nest(&mut st, hxy, 40));
            let mut small = PDTree::new();
            small.insert(&st, &[gxy], 0);
            for (q, want) in
                [(dxy, vec![0, 1]), (dab, vec![0]), (dxy16, vec![]), (dxy40, vec![]), (gxy, vec![0, 1, 4])]
            {
                let mut got = Vec::new();
                t.instances(&st, &[q], &mut got);
                got.sort();
                assert_eq!(got, want);
                let matched: Vec<u32> =
                    (0..stored.len() as u32).filter(|&i| lists(&st, &[q], &[stored[i as usize]])).collect();
                assert_eq!(got, matched);
                got.clear();
                small.instances(&st, &[q], &mut got);
                assert_eq!(got.is_empty(), q != gxy);
            }
        };
        std::thread::Builder::new().stack_size(crate::run::STACK).spawn(test).unwrap().join().unwrap();
    }

    /// A query of more than 2^40 symbols as a tree, 43 as a dag, is read:
    /// its generalizations are found at once, as it is and under a unifier.
    #[test]
    fn huge_queries_are_read() {
        let mut st = Store::new();
        let (g, h) = (st.sym("g", 2, false), st.sym("h", 2, false));
        let (a, b) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b) = (st.app(a, vec![]), st.app(b, vec![]));
        let (x, y) = (st.var(0), st.var(1));
        // g(d, d) n times from d
        let nest = |st: &mut Store, d: TermId, n: u32| (0..n).fold(d, |d, _| st.app(g, vec![d, d]));
        let (hab, hbb, hxy) = (st.app(h, vec![a, b]), st.app(h, vec![b, b]), st.app(h, vec![x, y]));
        let d = nest(&mut st, hab, 40);
        assert!(st.terms[d as usize].size > LARGE);
        // as `d`, but h(b, b) instead of h(a, b) on one side, and over
        // variables
        let (i, j) = (nest(&mut st, hab, 39), nest(&mut st, hbb, 39));
        let differs = st.app(g, vec![i, j]);
        let e = nest(&mut st, hxy, 40);
        // stored: [X, X], [X, Y], [g(X, X), Y], [g(X, Y), X], [a, X]
        let (gxx, gxy) = (st.app(g, vec![x, x]), st.app(g, vec![x, y]));
        let (z, w) = (st.var(2), st.var(3));
        let ee = st.app(g, vec![z, w]);
        let mut t = PDTree::new();
        for (k, s) in [[x, x], [x, y], [gxx, y], [gxy, x], [a, x]].iter().enumerate() {
            t.insert(&st, s, k as u32);
        }
        let all = |t: &mut PDTree, q: &[TermId], deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)>| {
            let (mut out, _) = tried(None, |found| match deref {
                Some(deref) => t.any_generalization_by(&st, q, 0, deref, found),
                None => t.any_generalization(&st, q, found),
            });
            out.sort();
            out
        };
        assert_eq!(all(&mut t, &[d, d], None), [0, 1, 2]);
        assert_eq!(all(&mut t, &[d, differs], None), [1, 2]);
        assert_eq!(all(&mut t, &[differs, d], None), [1]);
        assert_eq!(all(&mut t, &[e, d], None), [1, 2]);
        // Z and W of bank 0 stand for `e` of bank 1: under X := a and
        // Y := b there, `e` is `d`; under Y := a, it is not
        let mut u = Unifier::new(4, 4);
        assert!(u.unify(&st, x, 1, a, 0) && u.unify(&st, y, 1, b, 0));
        assert!(u.unify(&st, z, 0, e, 1) && u.unify(&st, w, 0, e, 1));
        let d1 = |t: TermId, b: u8| u.deref(&st, t, b);
        assert_eq!(all(&mut t, &[e, d], Some(&d1)), [1, 2]); // X and Y of bank 0 are unbound
        assert_eq!(all(&mut t, &[z, d], Some(&d1)), [0, 1, 2]);
        assert_eq!(all(&mut t, &[ee, z], Some(&d1)), [1, 2, 3]);
        assert_eq!(all(&mut t, &[z, differs], Some(&d1)), [1, 2]);
        let mut v = Unifier::new(4, 4);
        assert!(v.unify(&st, x, 1, a, 0) && v.unify(&st, y, 1, a, 0) && v.unify(&st, z, 0, e, 1));
        let d2 = |t: TermId, b: u8| v.deref(&st, t, b);
        assert_eq!(all(&mut t, &[z, d], Some(&d2)), [1, 2]);
    }

    /// Lists of more than 2^40 symbols as trees, 43 as dags, are kept
    /// beside the tree at once, and are found by a query of themselves, of
    /// an instance, and of a variable that stands for them under a unifier,
    /// without a walk of the trees.
    #[test]
    fn huge_lists_are_kept_beside() {
        let mut st = Store::new();
        let (g, h) = (st.sym("g", 2, false), st.sym("h", 2, false));
        let (a, b) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b) = (st.app(a, vec![]), st.app(b, vec![]));
        let (x, y, z, w) = (st.var(0), st.var(1), st.var(2), st.var(3));
        // g(d, d) n times from d
        let nest = |st: &mut Store, d: TermId, n: u32| (0..n).fold(d, |d, _| st.app(g, vec![d, d]));
        let (hab, hbb, hxy) = (st.app(h, vec![a, b]), st.app(h, vec![b, b]), st.app(h, vec![x, y]));
        let (d, e) = (nest(&mut st, hab, 40), nest(&mut st, hxy, 40));
        let (i, j) = (nest(&mut st, hab, 39), nest(&mut st, hbb, 39));
        let differs = st.app(g, vec![i, j]);
        let mut t = PDTree::with_large(LARGE);
        for (k, s) in [[e, e], [d, d], [x, y], [x, x], [a, x]].iter().enumerate() {
            t.insert(&st, s, k as u32);
        }
        assert_eq!(t.side.len(), 2);
        let gens = |t: &mut PDTree, q: &[TermId], deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)>| {
            tried(None, |found| match deref {
                Some(deref) => t.any_generalization_by(&st, q, 0, deref, found),
                None => t.any_generalization(&st, q, found),
            })
            .0
        };
        // the items of the tree, as `go` gives them, then the side list
        assert_eq!(gens(&mut t, &[e, e], None), [2, 3, 0]);
        assert_eq!(gens(&mut t, &[d, d], None), [2, 3, 0, 1]);
        assert_eq!(gens(&mut t, &[d, differs], None), [2]);
        assert_eq!(tried(Some(2), |found| t.any_generalization(&st, &[d, d], found)), (vec![2, 3, 0], true));
        // Z of bank 0 stands for `e` of bank 1, where X := a and Y := b,
        // so for `d`, and W for `d`
        let mut u = Unifier::new(4, 4);
        assert!(u.unify(&st, x, 1, a, 0) && u.unify(&st, y, 1, b, 0) && u.unify(&st, z, 0, e, 1));
        assert!(u.unify(&st, w, 0, d, 0));
        let by = |t: TermId, b: u8| u.deref(&st, t, b);
        assert_eq!(gens(&mut t, &[z, z], Some(&by)), [2, 3, 0, 1]);
        assert_eq!(gens(&mut t, &[z, w], Some(&by)), [2, 3, 0, 1]);
        assert_eq!(gens(&mut t, &[z, differs], Some(&by)), [2]);
        assert_eq!(gens(&mut t, &[e, z], Some(&by)), [2]); // X and Y of bank 0 are unbound
        // instances: the tree has none of a query over LARGE
        let insts = |t: &PDTree, q: &[TermId]| {
            let mut out = Vec::new();
            t.instances(&st, q, &mut out);
            out
        };
        assert_eq!(insts(&t, &[x, y]), [2, 3, 4, 0, 1]);
        assert_eq!(insts(&t, &[e, e]), [0, 1]);
        assert_eq!(insts(&t, &[d, e]), [1]);
        assert_eq!(insts(&t, &[x, x]), [3, 0, 1]);
    }

    /// The items of `t` in the order in which `go` and `inst` meet them: at
    /// a branching point, the variable children in order, then the symbol
    /// children. A query reaches some of them, in this order.
    fn tree_order(t: &PDTree) -> Vec<u32> {
        let mut out = Vec::new();
        let mut todo = vec![0u32];
        while let Some(n) = todo.pop() {
            let node = &t.nodes[n as usize];
            out.extend_from_slice(&node.items);
            todo.extend(node.kids.iter().rev().map(|&(_, c)| c));
            todo.extend(node.vars.iter().rev().map(|&(_, c)| c));
        }
        out
    }

    /// Does the list `p` match onto the list `t`, whose variables are
    /// constants? By `match_term`, which walks the shared subterms of a
    /// large pattern once.
    fn dag_lists(st: &Store, p: &[TermId], t: &[TermId]) -> bool {
        let mut n = 0;
        p.iter().for_each(|&x| st.max_var(x, &mut n));
        let (mut bind, mut trail) = (vec![None; n as usize], Vec::new());
        p.len() == t.len() && p.iter().zip(t).all(|(&x, &y)| match_term(st, x, y, &mut bind, &mut trail))
    }

    /// Queries larger than `LARGE`, which are read, against stored lists of
    /// which some are larger than `LARGE` too: as they are, and under
    /// unifiers over three banks where some variables of each bank stay
    /// unbound, so that a variable and the same variable of another bank
    /// differ. The items come in the order of the tree, and are exactly
    /// those of matching onto the query or onto its resolved instance; a
    /// search stops at the item where `found` holds. A tree `with_large`
    /// gives the items of a tree of its small lists, then those of the side
    /// list. Instances too.
    #[test]
    fn large_queries_keep_the_order_of_the_tree() {
        let test = || {
            let mut st = Store::new();
            let pool = shared_terms(&mut st, 0x1f83d9abfb41bd6b, 200, 1000);
            let syms =
                (st.sym("f", 2, false), st.sym("g", 1, false), st.sym("a", 0, false), st.sym("b", 0, false));
            let k = st.sym("k", 2, false);
            // k(d, d) n times from d
            let nest = |st: &mut Store, d: TermId, n: u64| (0..n).fold(d, |d, _| st.app(k, vec![d, d]));
            let mut next = numbers(0x5be0cd19137e2179);
            let mut stored: Vec<Vec<TermId>> = Vec::new();
            for i in 0..120 {
                let mut s = Vec::new();
                for _ in 0..2 {
                    s.push(match next(6) {
                        // two lists longer than LARGE
                        _ if i < 2 => {
                            let p = random_term(&mut st, &mut next, syms, 2);
                            nest(&mut st, p, 14)
                        }
                        0 => pool[next(pool.len() as u64) as usize],
                        1 => {
                            let p = random_term(&mut st, &mut next, syms, 2);
                            let n = next(12);
                            nest(&mut st, p, n)
                        }
                        _ => random_term(&mut st, &mut next, syms, 2),
                    });
                }
                stored.push(s);
            }
            // lists whose variables repeat, so that a branching point has
            // several variable children that a large query takes
            let (x, y) = (st.var(0), st.var(1));
            let (fxx, fxy) = (st.app(syms.0, vec![x, x]), st.app(syms.0, vec![x, y]));
            for s in [[x, x], [x, y], [fxy, x], [fxx, y], [x, fxy], [y, x]] {
                stored.push(s.to_vec());
            }
            let sizes: Vec<u32> = stored.iter().map(|s| list_size(&st, s)).collect();
            assert!(sizes[0] > LARGE && sizes[1] > LARGE);
            let mut t = PDTree::new();
            for (i, s) in stored.iter().enumerate() {
                t.insert(&st, s, i as u32);
            }
            let order = tree_order(&t);
            // trees that keep the lists larger than `l` beside them, and the
            // order of a tree of the other lists
            let mut trees: Vec<(u32, PDTree, Vec<u32>)> = [0, 40, LARGE]
                .iter()
                .map(|&l| {
                    let (mut beside, mut small) = (PDTree::with_large(l), PDTree::new());
                    for (i, s) in stored.iter().enumerate() {
                        beside.insert(&st, s, i as u32);
                        if sizes[i] <= l {
                            small.insert(&st, s, i as u32);
                        }
                    }
                    (l, beside, tree_order(&small))
                })
                .collect();
            // the items of a tree in `order` with the lists larger than
            // `large` beside it, when the lists `ok` match
            let expect = |order: &[u32], large: u32, ok: &[bool]| {
                let mut want: Vec<u32> = order.iter().copied().filter(|&i| ok[i as usize]).collect();
                want.extend(
                    (0..stored.len() as u32).filter(|&i| sizes[i as usize] > large && ok[i as usize]),
                );
                want
            };
            let (a, b) = (st.app(syms.2, vec![]), st.app(syms.3, vec![]));
            let mut ground = vec![a, b];
            ground.extend(pool.iter().copied().filter(|&p| st.is_ground(p)).take(20));
            let huge = nest(&mut st, ground[ground.len() - 1], 20);
            ground.push(huge);
            let mut counts = [0usize; 7];
            for _ in 0..3 {
                // bank 2: ground terms or unbound; bank 1: terms of bank 2,
                // some of them nests of up to 2^24 copies, or unbound; bank 0:
                // ground terms, terms of bank 1, or unbound. `value` keeps
                // the term each variable of bank 0 is bound to: in the
                // query, of bank 0, it is the same term if it is ground, and
                // otherwise a term over other variables
                let mut u = Unifier::new(4, 4);
                u.reset_banks(&[4, 4, 4]);
                for v in 0..4 {
                    let x = st.var(v);
                    if next(3) != 0 {
                        let g = ground[next(ground.len() as u64) as usize];
                        assert!(u.unify(&st, x, 2, g, 2));
                    }
                }
                for v in 0..4 {
                    let x = st.var(v);
                    if next(4) != 0 {
                        let p = random_term(&mut st, &mut next, syms, 2);
                        let n = if next(2) == 0 { next(25) } else { 0 };
                        let p = nest(&mut st, p, n);
                        assert!(u.unify(&st, x, 1, p, 2));
                    }
                }
                let mut value = [None; 4];
                for (v, e) in value.iter_mut().enumerate() {
                    let x = st.var(v as u32);
                    match next(4) {
                        0 => {}
                        1 => {
                            let g = ground[next(ground.len() as u64) as usize];
                            assert!(u.unify(&st, x, 0, g, 0));
                            *e = Some(g);
                        }
                        _ => {
                            let p = random_term(&mut st, &mut next, syms, 2);
                            let n = if next(3) == 0 { next(25) } else { 0 };
                            let p = nest(&mut st, p, n);
                            assert!(u.unify(&st, x, 0, p, 1));
                            *e = Some(p);
                        }
                    }
                }
                for _ in 0..60 {
                    let q: Vec<TermId> = if next(2) == 0 {
                        // an instance of a stored list, where a variable
                        // stands for a term of the pool, for a nest of up to
                        // 2^29 copies of one, or at each occurrence for a
                        // variable of bank 0 or for its `value`
                        let s = stored[next(stored.len() as u64) as usize].clone();
                        let mut sigma = Vec::new();
                        for _ in 0..4 {
                            let i = next(4) as usize;
                            sigma.push(match next(4) {
                                0 => (pool[next(pool.len() as u64) as usize], None),
                                1 => {
                                    let p = pool[next(pool.len() as u64) as usize];
                                    let n = next(30);
                                    (nest(&mut st, p, n), None)
                                }
                                _ => (st.var(i as u32), value[i]),
                            });
                        }
                        if list_size(&st, &s) <= 2000 {
                            s.iter().map(|&x| mixed(&mut st, x, &sigma, &mut next)).collect()
                        } else {
                            let sigma: Vec<TermId> = sigma.iter().map(|x| x.0).collect();
                            let mut memo = HashMap::new();
                            s.iter().map(|&x| subst(&mut st, x, &sigma, &mut memo)).collect()
                        }
                    } else {
                        (0..2)
                            .map(|_| {
                                let p = pool[next(pool.len() as u64) as usize];
                                let n = if next(2) == 0 { next(30) } else { 0 };
                                nest(&mut st, p, n)
                            })
                            .collect()
                    };
                    let (mut names, mut memo) = (Default::default(), Default::default());
                    let resolved: Vec<TermId> =
                        q.iter().map(|&x| u.resolve_memo(&mut st, x, 0, &mut names, &mut memo)).collect();
                    let d = |x: TermId, b: u8| u.deref(&st, x, b);
                    let mut oks = Vec::new();
                    for (by, target) in [(false, &q), (true, &resolved)] {
                        let ok: Vec<bool> = stored.iter().map(|s| dag_lists(&st, s, target)).collect();
                        let deref: Option<&dyn Fn(TermId, u8) -> (TermId, u8)> =
                            if by { Some(&d) } else { None };
                        let search = |t: &mut PDTree, found: &mut dyn FnMut(u32) -> bool| match deref {
                            Some(deref) => t.any_generalization_by(&st, &q, 0, deref, found),
                            None => t.any_generalization(&st, &q, found),
                        };
                        let mut check = |t: &mut PDTree, want: Vec<u32>| {
                            let (got, hit) = tried(None, |found| search(t, found));
                            assert!(got == want && !hit, "under a unifier: {by}");
                            if !got.is_empty() {
                                let k = next(got.len() as u64) as usize;
                                assert_eq!(
                                    tried(Some(k), |found| search(t, found)),
                                    (got[..=k].to_vec(), true)
                                );
                            }
                            got.len()
                        };
                        let n = check(&mut t, expect(&order, u32::MAX, &ok));
                        let large = list_size(&st, target) > LARGE;
                        counts[by as usize] += large as usize;
                        counts[2 + by as usize] += (large && n > 0) as usize;
                        for (l, beside, small) in trees.iter_mut() {
                            check(beside, expect(small, *l, &ok));
                        }
                        oks.push(ok);
                    }
                    // found only under the unifier
                    counts[4] += oks[1].iter().zip(&oks[0]).any(|(&x, &y)| x && !y) as usize;
                    let ok: Vec<bool> = stored.iter().map(|s| dag_lists(&st, &q, s)).collect();
                    let mut got = Vec::new();
                    t.instances(&st, &q, &mut got);
                    assert_eq!(got, expect(&order, u32::MAX, &ok), "instances");
                    counts[5] += got.len();
                    for (l, beside, small) in &trees {
                        got.clear();
                        beside.instances(&st, &q, &mut got);
                        assert_eq!(got, expect(small, *l, &ok), "instances beside");
                        counts[6] += got.len();
                    }
                }
            }
            assert!(
                counts[0] >= 50
                    && counts[1] >= 50
                    && counts[2] >= 20
                    && counts[3] >= 20
                    && counts[4] >= 10
                    && counts[5] >= 20
                    && counts[6] >= 60,
                "too few cases: {counts:?}"
            );
        };
        std::thread::Builder::new().stack_size(crate::run::STACK).spawn(test).unwrap().join().unwrap();
    }

    /// Over three banks, where some variables of each bank stay unbound,
    /// `equal_under` is the equality of the resolved terms, and
    /// `match_under` is `match_term` onto the resolved term, with the same
    /// bindings once resolved.
    #[test]
    fn under_a_unifier_is_as_resolved() {
        let mut st = Store::new();
        let pool = shared_terms(&mut st, 0x3c6ef372fe94f82b, 150, 3000);
        let syms =
            (st.sym("f", 2, false), st.sym("g", 1, false), st.sym("a", 0, false), st.sym("b", 0, false));
        let k = st.sym("k", 2, false);
        // k(d, d) n times from d
        let nest = |st: &mut Store, d: TermId, n: u64| (0..n).fold(d, |d, _| st.app(k, vec![d, d]));
        let mut next = numbers(0xa54ff53a5f1d36f1);
        let (a, b) = (st.app(syms.2, vec![]), st.app(syms.3, vec![]));
        let mut ground = vec![a, b];
        ground.extend(pool.iter().copied().filter(|&p| st.is_ground(p)).take(20));
        let (mut equal_pairs, mut matches) = ([0usize; 2], [0usize; 2]);
        for _ in 0..20 {
            // the terms compared, each with its bank: the variables, the
            // terms they are bound to, and terms of the pool with instances
            // of them where a variable bound to a ground term is replaced by
            // that term at some of its occurrences
            let mut u = Unifier::new(4, 4);
            u.reset_banks(&[4, 4, 4]);
            let mut terms: Vec<(TermId, u8)> = Vec::new();
            let mut sigma: Vec<Vec<(TermId, Option<TermId>)>> = vec![Vec::new(); 3];
            for bank in (0..3u8).rev() {
                for v in 0..4 {
                    let x = st.var(v);
                    terms.push((x, bank));
                    let mut value = None;
                    match next(4) {
                        0 => {}
                        1 => {
                            let g = ground[next(ground.len() as u64) as usize];
                            let n = if next(2) == 0 { next(20) } else { 0 };
                            let g = nest(&mut st, g, n);
                            assert!(u.unify(&st, x, bank, g, bank));
                            value = Some(g);
                        }
                        _ if bank < 2 => {
                            let p = if next(2) == 0 {
                                random_term(&mut st, &mut next, syms, 2)
                            } else {
                                pool[next(pool.len() as u64) as usize]
                            };
                            let n = if next(3) == 0 { next(20) } else { 0 };
                            let p = nest(&mut st, p, n);
                            let into = if bank == 0 && next(2) == 0 { 2 } else { bank + 1 };
                            assert!(u.unify(&st, x, bank, p, into));
                            terms.push((p, into));
                        }
                        _ => {}
                    }
                    sigma[bank as usize].push((x, value));
                }
            }
            for _ in 0..40 {
                let p = pool[next(pool.len() as u64) as usize];
                let bank = next(3) as u8;
                let q = mixed(&mut st, p, &sigma[bank as usize], &mut next);
                let n = if next(3) == 0 { next(20) } else { 0 };
                let (p, q) = (nest(&mut st, p, n), nest(&mut st, q, n));
                terms.extend([(p, bank), (q, bank), (p, (bank + 1) % 3)]);
            }
            let (mut names, mut memo) = (Default::default(), Default::default());
            let mut resolve =
                |st: &mut Store, (t, bank): (TermId, u8)| u.resolve_memo(st, t, bank, &mut names, &mut memo);
            let resolved: Vec<TermId> = terms.iter().map(|&x| resolve(&mut st, x)).collect();
            let patterns: Vec<TermId> = (0..30)
                .map(|_| match next(3) {
                    0 => pool[next(pool.len() as u64) as usize],
                    _ => random_term(&mut st, &mut next, syms, 3),
                })
                .collect();
            let d = |x: TermId, bank: u8| u.deref(&st, x, bank);
            let mut equal = FxHashSet::default();
            for _ in 0..400 {
                // a term and the next one, often an instance of it, half of
                // the time
                let i = next(terms.len() as u64) as usize;
                let j = if next(2) == 0 {
                    (i + 1).min(terms.len() - 1)
                } else {
                    next(terms.len() as u64) as usize
                };
                let same = equal_under(&st, &d, terms[i], terms[j], &mut equal);
                assert_eq!(same, resolved[i] == resolved[j]);
                equal_pairs[same as usize] += 1;
            }
            let mut bound = Vec::new();
            for &p in &patterns {
                let mut n = 0;
                st.max_var(p, &mut n);
                for (&t, &r) in terms.iter().zip(&resolved) {
                    let mut bind = vec![None; n as usize];
                    let (mut done, mut equal) = (FxHashSet::default(), FxHashSet::default());
                    let matched = match_under(&st, &d, p, t, &mut bind, &mut done, &mut equal);
                    let (mut want, mut trail) = (vec![None; n as usize], Vec::new());
                    assert_eq!(matched, match_term(&st, p, r, &mut want, &mut trail));
                    matches[matched as usize] += 1;
                    if matched {
                        bound.push((bind, want));
                    }
                }
            }
            for (bind, want) in bound {
                let got: Vec<Option<TermId>> = bind.iter().map(|x| x.map(|x| resolve(&mut st, x))).collect();
                assert_eq!(got, want);
            }
        }
        assert!(
            equal_pairs[0] >= 500 && equal_pairs[1] >= 500 && matches[1] >= 1000,
            "too few cases: {equal_pairs:?} {matches:?}"
        );
    }

    /// Lists and queries of `LARGE` - 1 to `LARGE` + 2 symbols, chains of a
    /// unary symbol: a list goes beside the tree past `LARGE`, a query as it
    /// is is read past `LARGE`, a query under a unifier is read once its
    /// flattening has more than `LARGE` positions, and a query of instances
    /// skips the tree once it is longer than `LARGE` and than every list.
    /// The items are those of matching, in the order of the tree, then the
    /// side list.
    #[test]
    fn the_bounds_at_large_are_exact() {
        let test = || {
            let mut st = Store::new();
            let (f, h) = (st.sym("f", 1, false), st.sym("h", 2, false));
            let a = st.sym("a", 0, false);
            let a = st.app(a, vec![]);
            let (x, y, z) = (st.var(0), st.var(1), st.var(2));
            // n times f from d: n + 1 symbols
            let chain = |st: &mut Store, d: TermId, n: u32| (0..n).fold(d, |d, _| st.app(f, vec![d]));
            let l = LARGE;
            let stored = [
                chain(&mut st, a, l - 1),
                chain(&mut st, a, l),
                chain(&mut st, x, l - 1),
                chain(&mut st, x, l),
                x,
                chain(&mut st, a, l - 2),
            ];
            let queries = [
                chain(&mut st, a, l - 2),
                chain(&mut st, a, l - 1),
                chain(&mut st, a, l),
                chain(&mut st, a, l + 1),
                chain(&mut st, x, l - 2),
                chain(&mut st, x, l - 1),
                chain(&mut st, x, l),
                chain(&mut st, x, l + 1),
                chain(&mut st, y, l),
            ];
            // Z of bank 0 stands for f^10(a) of bank 1: f^(L-10)(Z) is
            // f^L(a), and f^(L-11)(Z) is f^(L-1)(a), whose flattening has
            // exactly LARGE positions
            let mut u = Unifier::new(4, 4);
            let c10 = chain(&mut st, a, 10);
            assert!(u.unify(&st, z, 0, c10, 1));
            let (cz, cz1) = (chain(&mut st, z, l - 10), chain(&mut st, z, l - 11));
            let (fa, fa1) = (queries[2], queries[1]);
            let pairs = [st.app(h, vec![cz, fa]), st.app(h, vec![fa, cz]), st.app(h, vec![cz1, fa])];
            let (hxx, hxy) = (st.app(h, vec![x, x]), st.app(h, vec![x, y]));
            let d = |t: TermId, b: u8| u.deref(&st, t, b);
            for large in [l, u32::MAX] {
                let (mut t, mut t2) = (PDTree::with_large(large), PDTree::with_large(large));
                for (i, &s) in stored.iter().enumerate() {
                    t.insert(&st, &[s], i as u32);
                }
                t2.insert(&st, &[hxx], 0);
                t2.insert(&st, &[hxy], 1);
                let side: Vec<u32> = (0..stored.len() as u32)
                    .filter(|&i| st.terms[stored[i as usize] as usize].size > large)
                    .collect();
                assert_eq!(t.side.len(), side.len());
                assert_eq!(side.len(), if large == l { 2 } else { 0 });
                let mut small = PDTree::new();
                for (i, &s) in stored.iter().enumerate() {
                    if !side.contains(&(i as u32)) {
                        small.insert(&st, &[s], i as u32);
                    }
                }
                let order = tree_order(&small);
                // the items, in order, of the stored lists `fits` accepts
                let expect = |fits: &dyn Fn(TermId) -> bool| {
                    let mut want: Vec<u32> =
                        order.iter().copied().filter(|&i| fits(stored[i as usize])).collect();
                    want.extend(side.iter().copied().filter(|&i| fits(stored[i as usize])));
                    want
                };
                for &q in &queries {
                    let size = st.terms[q as usize].size;
                    let want = expect(&|s| lists(&st, &[s], &[q]));
                    assert_eq!(tried(None, |found| t.any_generalization(&st, &[q], found)).0, want, "{size}");
                    let want = expect(&|s| lists(&st, &[q], &[s]));
                    let mut got = Vec::new();
                    t.instances(&st, &[q], &mut got);
                    assert_eq!(got, want, "{size}");
                }
                for (q, r) in [(cz, fa), (cz1, fa1)] {
                    let want = expect(&|s| lists(&st, &[s], &[r]));
                    assert_eq!(tried(None, |found| t.any_generalization_by(&st, &[q], 0, &d, found)).0, want);
                }
                // h(X, X) meets two subterms that are equal only under the
                // unifier
                for (q, want) in pairs.iter().zip([vec![0, 1], vec![0, 1], vec![1]]) {
                    assert_eq!(
                        tried(None, |found| t2.any_generalization_by(&st, &[*q], 0, &d, found)).0,
                        want
                    );
                }
            }
        };
        std::thread::Builder::new().stack_size(crate::run::STACK).spawn(test).unwrap().join().unwrap();
    }
}
