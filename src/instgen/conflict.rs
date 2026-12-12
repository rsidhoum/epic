//! Conflicts: selected literals of opposite sign that unify. Each asks for
//! a more specific instance.
//!
//! An instance is made once. With dismatching constraints (`dism`, as
//! iProver's), an instance is not made either from an instance that made
//! a more general one before: that one covers it, and its own conflicts
//! ask for it if need be.

use super::InstGen;
use super::lambda::GUESS;
use super::schema::Key;
use crate::index::fingerprint::{self, Index};
use crate::index::pdtree::PDTree;
use crate::store::{AtomId, Store, TermId};
use crate::unify::Unifier;
use rustc_hash::FxHashMap;
use std::cmp::Reverse;

/// A literal that has been selected at some point.
pub(super) struct Lit {
    pub(super) atom: AtomId,
    pub(super) val: bool,
    pub(super) ground: bool,
    /// A variable applied to arguments (see `lambda`).
    pub(super) flexible: bool,
    pub(super) nvars: u32,
    /// Literals of opposite sign that unify with this one (closed pairs
    /// are left out).
    pub(super) partners: Vec<u32>,
    /// The round in which it was last selected, and by which instances.
    pub(super) stamp: usize,
    pub(super) owners: Vec<(u32, u32)>,
    pub(super) prev_owners: Vec<(u32, u32)>,
    /// Newly selected this round, or by a new owner: its pairs must be
    /// looked at again.
    pub(super) fresh: bool,
    /// Selected in every model.
    pub(super) always: bool,
    /// Waiting in the queue of literals to expand.
    pub(super) queued: bool,
    /// The instances made from its conflicts (as the literal of the
    /// instance specialized).
    pub(super) activity: u32,
}

/// A conflict found and not yet turned into an instance: literal `lit` of
/// (a variant of) instance `inst` against `partner`.
#[derive(Clone, Copy)]
pub(super) struct Pending {
    pub(super) inst: u32,
    pub(super) variant: u32,
    pub(super) lit: u32,
    pub(super) partner: u32,
}

impl InstGen<'_> {
    /// The instance `theta . u` of variant `k` of instance `i` (in bank
    /// `b`), if it is new and more specific.
    pub(super) fn specialize(&mut self, i: usize, k: usize, u: &Unifier, b: u8) -> Option<Key> {
        let theta = self.insts[i].variants[k].theta.clone();
        let mut names = FxHashMap::default();
        let new: Vec<TermId> = theta.iter().map(|&t| u.resolve(self.r.st, t, b, &mut names)).collect();
        self.instance_key(i, new)
    }

    /// The same, at the values `vals` of the first variables.
    pub(super) fn specialize_at(&mut self, i: usize, k: usize, vals: &[TermId]) -> Option<Key> {
        let theta = self.insts[i].variants[k].theta.clone();
        let mut next = 0;
        vals.iter().for_each(|&t| self.r.st.max_var(t, &mut next));
        let mut n = 0;
        theta.iter().for_each(|&t| self.r.st.max_var(t, &mut n));
        // variables without a value stay apart
        let own: Vec<TermId> = (0..n)
            .map(|v| vals.get(v as usize).copied().unwrap_or_else(|| self.r.st.var(next + v)))
            .collect();
        let (mut memo, mut names) = (FxHashMap::default(), FxHashMap::default());
        let u = Unifier::new(0, 0);
        let mut new = Vec::with_capacity(theta.len());
        for t in theta {
            let t = self.r.st.subst_term(t, &|v| own.get(v as usize).copied(), &mut memo);
            new.push(u.resolve(self.r.st, t, 0, &mut names));
        }
        self.instance_key(i, new)
    }

    fn instance_key(&mut self, i: usize, new: Vec<TermId>) -> Option<Key> {
        let si = self.insts[i].schema;
        let new = self.relift(si, new);
        if new == self.insts[i].theta {
            return None; // a renaming
        }
        let key = (si, new);
        if self.inst_keys.contains(&key) {
            return None;
        }
        if self.opts.dismatching && self.dismatched(i, &key) {
            self.stats.dismatched += 1;
            return None;
        }
        Some(key)
    }

    /// With dismatching constraints: is `key`, asked for by instance `i`, an
    /// instance of one that `i` asked for before? Each instance carries the
    /// constraint that it is not one of those: their own instances belong
    /// to them, and a conflict of `i` that asks for one is left to the
    /// instance that covers it. Otherwise the constraint of `i` gets `key`.
    fn dismatched(&mut self, i: usize, key: &Key) -> bool {
        let (si, theta) = (key.0, &key.1);
        let made = self.made.entry(si).or_insert_with(PDTree::new);
        let from = &self.made_from;
        if made.any_generalization(self.r.st, theta, &mut |x| from[x as usize] == i as u32) {
            return true;
        }
        made.insert(self.r.st, theta, self.made_from.len() as u32);
        self.made_from.push(i as u32);
        false
    }

    pub(super) fn atom_cost(&self, a: AtomId) -> u32 {
        let mut c = 0u32;
        for &t in self.r.st.atoms[a as usize].args.iter() {
            let ti = &self.r.st.terms[t as usize];
            c = c.saturating_add(ti.weight + 8 * ti.eps_depth);
        }
        c
    }

    pub(super) fn push_pending(&mut self, p: Pending, cost: u32) {
        let id = self.pool.len();
        self.pool.push(Some(p));
        self.pool_live += 1;
        self.pool_by_cost.push(Reverse((cost, id)));
    }

    /// The instance that a pending conflict asks for, if it is new.
    pub(super) fn resolve_pending(&mut self, p: Pending) -> Option<Key> {
        if p.partner >= GUESS {
            return self.resolve_guess(p);
        }
        let (a, b) = (p.lit as usize, p.partner as usize);
        let mut u = Unifier::new(self.lits[a].nvars as usize, self.lits[b].nvars as usize);
        let aargs = self.r.st.atoms[self.lits[a].atom as usize].args.clone();
        let bargs = self.r.st.atoms[self.lits[b].atom as usize].args.clone();
        if !aargs.iter().zip(bargs.iter()).all(|(&x, &y)| u.unify(self.r.st, x, 0, y, 1)) {
            return None;
        }
        self.stats.specialized += 1;
        self.specialize(p.inst as usize, p.variant as usize, &u, 0)
    }

    /// Expand queued literals into pending conflicts until the pool holds
    /// `want` of them. A literal that is no longer selected is dropped: it
    /// is queued again when it is selected again. A pair of two queued
    /// literals is left to the one expanded last, so that it is looked at
    /// only when both are selected.
    pub(super) fn process_queue(&mut self, want: usize) {
        let round = self.r.stats.rounds;
        while self.pool_live < want && !self.r.config.expired() {
            let Some(a) = self.next_queued() else { break };
            let a = a as usize;
            self.lits[a].queued = false;
            if self.lits[a].stamp != round {
                continue;
            }
            self.guess(a);
            let wa = self.atom_cost(self.lits[a].atom);
            for x in 0..self.lits[a].partners.len() {
                let b = self.lits[a].partners[x] as usize;
                self.stats.scanned += 1;
                let lb = &self.lits[b];
                if lb.stamp != round || lb.queued {
                    continue;
                }
                // the partner relation already says that the literals unify
                let cost = wa + self.atom_cost(lb.atom);
                for k in 0..self.lits[a].owners.len() {
                    let (i, v) = self.lits[a].owners[k];
                    self.push_pending(
                        Pending { inst: i, variant: v, lit: a as u32, partner: b as u32 },
                        cost,
                    );
                }
                for k in 0..self.lits[b].owners.len() {
                    let (i, v) = self.lits[b].owners[k];
                    self.push_pending(
                        Pending { inst: i, variant: v, lit: b as u32, partner: a as u32 },
                        cost,
                    );
                }
            }
        }
    }

    /// The next literal to expand: alternately the cheapest and the oldest.
    pub(super) fn next_queued(&mut self) -> Option<u32> {
        self.queue_picks += 1;
        if !self.opts.cheapest_first || self.queue_picks.is_multiple_of(self.opts.age_ratio + 1) {
            while let Some(a) = self.queue.pop_front() {
                if self.lits[a as usize].queued {
                    return Some(a);
                }
            }
        }
        while let Some(Reverse((_, a))) = self.queue_by_cost.pop() {
            if self.lits[a as usize].queued {
                return Some(a);
            }
        }
        while let Some(a) = self.queue.pop_front() {
            if self.lits[a as usize].queued {
                return Some(a);
            }
        }
        None
    }

    /// The next pending conflict: alternately the cheapest and the oldest.
    pub(super) fn pop_pending(&mut self) -> Option<Pending> {
        self.pool_picks += 1;
        if self.pool_picks.is_multiple_of(self.opts.age_ratio + 1) {
            while self.pool_oldest < self.pool.len() {
                self.pool_oldest += 1;
                if let Some(k) = self.pool[self.pool_oldest - 1].take() {
                    self.pool_live -= 1;
                    return Some(k);
                }
            }
        }
        while let Some(Reverse((_, id))) = self.pool_by_cost.pop() {
            if let Some(k) = self.pool[id].take() {
                self.pool_live -= 1;
                return Some(k);
            }
        }
        None
    }

    /// The record of a selected literal; a new literal is unified with all
    /// literals of opposite sign.
    pub(super) fn lit(&mut self, atom: AtomId, val: bool) -> u32 {
        if let Some(&id) = self.lit_of.get(&(atom, val)) {
            return id;
        }
        let st: &Store = self.r.st;
        let (pred, ground) = (st.atoms[atom as usize].pred, st.atoms[atom as usize].ground);
        let flexible = self.lambdas.as_ref().is_some_and(|l| l.flexible(st, atom));
        let args = &st.atoms[atom as usize].args;
        let mut nvars = 0;
        for &t in args.iter() {
            st.max_var(t, &mut nvars);
        }
        let fp = fingerprint::fingerprint(st, args);
        let id = self.lits.len() as u32;
        let mut partners = Vec::new();
        let mut u = std::mem::take(&mut self.unifier);
        let mut cands = Vec::new();
        if let Some(index) = self.lit_index.get(&(pred, !val)) {
            index.unifiable(&fp, &mut cands);
            for (n, &b) in cands.iter().enumerate() {
                if n % 64 == 63 && self.r.config.expired() {
                    break; // the search is over anyway
                }
                let lb = &self.lits[b as usize];
                if ground && lb.ground || flexible && lb.flexible {
                    continue;
                }
                self.stats.unifications += 1;
                u.reset(nvars as usize, lb.nvars as usize);
                let bargs = &st.atoms[lb.atom as usize].args;
                if args.iter().zip(bargs.iter()).all(|(&p, &q)| u.unify(st, p, 0, q, 1)) {
                    partners.push(b);
                }
            }
        }
        self.unifier = u;
        for &b in &partners {
            self.lits[b as usize].partners.push(id);
        }
        self.lits.push(Lit {
            atom,
            val,
            ground,
            flexible,
            nvars,
            partners,
            stamp: 0,
            owners: Vec::new(),
            prev_owners: Vec::new(),
            fresh: true,
            always: false,
            queued: false,
            activity: 0,
        });
        self.lit_of.insert((atom, val), id);
        self.lit_index.entry((pred, val)).or_insert_with(Index::new).insert(&fp, id);
        id
    }

    /// Select a literal, grounded as `ground`, for the instance `owner`.
    pub(super) fn select(
        &mut self,
        (atom, val): (AtomId, bool),
        ground: AtomId,
        owner: Option<(u32, u32)>,
        sel: &mut Vec<u32>,
    ) {
        if self.r.st.atoms[atom as usize].ground && (self.generic[atom as usize] || !self.r.has_atom(atom)) {
            return;
        }
        if self.select_unfolded((atom, val), ground, owner, sel) {
            return;
        }
        let id = self.lit(atom, val) as usize;
        if let Some(eq) = &mut self.eq {
            if self.r.has_atom(ground) {
                eq.ground.push((ground, val));
            }
            self.lits[id].always |= match owner {
                None => eq.is_unit((atom, val)),
                Some((i, _)) => self.schemas[self.insts[i as usize].schema as usize].unit,
            };
        }
        let round = self.r.stats.rounds;
        let l = &mut self.lits[id];
        if l.stamp != round {
            l.fresh = l.stamp + 1 != round;
            l.stamp = round;
            l.prev_owners = std::mem::take(&mut l.owners);
            sel.push(id as u32);
        }
        if let (Some(o), false) = (owner, l.ground) {
            if !l.fresh && !l.prev_owners.contains(&o) {
                l.fresh = true;
            }
            l.owners.push(o);
        }
    }
}
