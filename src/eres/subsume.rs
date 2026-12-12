//! Forward subsumption in `eres`, against the active clauses, as E and
//! Vampire do: new clauses are tested against them, the last subsumers
//! first, and the given clause again before it is activated. Kept clauses
//! are not indexed: with one predicate and deep terms, an index of them
//! returned hundreds of candidates per new clause and took most of the
//! time.
//!
//! A new clause of at most `PAIR_MAX` literals asks perfect discrimination
//! trees of the active clauses by two literals at once (one for a unit
//! clause), so a two-literal or unit clause found subsumes it outright and
//! a longer one has two literals matching at once before it is matched
//! whole; a longer new clause asks a discrimination tree by one literal, as
//! the pairs grow as the square of its length.

use super::*;
use crate::subsume::undo;
use std::cmp::Reverse;

/// How many recent subsumers are tested first.
const RECENT: usize = 8;

/// New clauses of at most this many literals look for subsumers by pairs
/// of their literals, longer ones by single literals: the pairs grow as the
/// square of the length.
const PAIR_MAX: usize = 6;

impl Eres {
    /// Indexes clause `c` for forward subsumption of new clauses: in
    /// `by_lit`, and in `sub1`, `sub2` or `subs`.
    pub(super) fn index_subsumer(&mut self, st: &Store, c: u32) {
        let (id, lits) = (c, self.clauses[c as usize].lits.clone());
        let mut by: Vec<Lit> = lits.to_vec();
        by.sort_by_key(|&(a, s)| {
            let q = self.queries.get(&(st.atoms[a as usize].pred, s)).copied().unwrap_or(0);
            (Reverse(lit_weight(st, a)), q)
        });
        let key = st.atoms[by[0].0 as usize].pred;
        self.by_lit.entry((key, by[0].1)).or_insert_with(DTree::new).insert(
            st,
            &st.atoms[by[0].0 as usize].args,
            id,
        );
        if lits.len() == 1 {
            let (a, s) = lits[0];
            let info = &st.atoms[a as usize];
            let tree = self.sub1.entry((info.pred, s)).or_insert_with(PDTree::new);
            tree.insert(st, &info.args, id);
            if let Some([x, y]) = self.sides(st, a) {
                self.sub1.entry((st.atoms[a as usize].pred, s)).or_insert_with(PDTree::new).insert(
                    st,
                    &[y, x],
                    id,
                );
            }
        } else {
            let (mut x, mut y) = if lits.len() == 2 { (lits[0], lits[1]) } else { (by[0], by[1]) };
            if lit_key(st, x) > lit_key(st, y) {
                std::mem::swap(&mut x, &mut y);
            }
            let (kx, ky) = (lit_key(st, x), lit_key(st, y));
            let mut args = Vec::new();
            pair_args(st, x.0, y.0, &mut args);
            let trees = if lits.len() == 2 { &mut self.sub2 } else { &mut self.subs };
            trees.entry((kx.0, kx.1, ky.0, ky.1)).or_insert_with(PDTree::new).insert(st, &args, id);
        }
    }

    /// Is `lits` (weight `weight`, mask `mask`, features `fv`) subsumed by
    /// an indexed clause?
    pub(super) fn forward_subsumed(
        &mut self,
        st: &Store,
        lits: &[Lit],
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
    ) -> bool {
        self.subsumed_recent(st, lits, weight, mask, fv)
            || if lits.len() <= PAIR_MAX {
                self.subsumed_short(st, lits)
                    || lits.len() >= 3 && self.subsumed_by_pairs(st, lits, weight, mask, fv)
            } else {
                self.subsumed_by_lit(st, lits, weight, mask, fv)
            }
    }

    /// Is `lits` subsumed by an active unit clause or two-literal clause?
    fn subsumed_short(&mut self, st: &Store, lits: &[Lit]) -> bool {
        for &(a, s) in lits {
            let info = &st.atoms[a as usize];
            if let Some(t) = self.sub1.get_mut(&(info.pred, s)) {
                let mut hit = NONE;
                if t.any_generalization(st, &info.args, &mut |d| {
                    hit = d;
                    true
                }) {
                    self.stats.sub_short += 1;
                    self.note_subsumer(hit);
                    return true;
                }
            }
        }
        if self.sub2.is_empty() {
            return false;
        }
        for &x in lits {
            let kx = lit_key(st, x);
            for &y in lits {
                let ky = lit_key(st, y);
                if x == y || kx > ky {
                    continue;
                }
                let Some(t) = self.sub2.get_mut(&(kx.0, kx.1, ky.0, ky.1)) else { continue };
                pair_args(st, x.0, y.0, &mut self.pbuf);
                let mut hit = NONE;
                if t.any_generalization(st, &self.pbuf, &mut |d| {
                    hit = d;
                    true
                }) {
                    self.stats.sub_short += 1;
                    self.note_subsumer(hit);
                    return true;
                }
            }
        }
        false
    }

    /// Is `lits` (three to `PAIR_MAX` literals, weight `weight`, mask `mask`,
    /// features `fv`) subsumed by an active clause of three literals or more,
    /// one of `subs` found under two of its literals? Each is tested once
    /// (after `subsumed_recent`).
    fn subsumed_by_pairs(&mut self, st: &Store, lits: &[Lit], weight: u32, mask: u64, fv: &[u8; 32]) -> bool {
        for &x in lits {
            let kx = lit_key(st, x);
            for &y in lits {
                let ky = lit_key(st, y);
                if x == y || kx > ky {
                    continue;
                }
                let Some(t) = self.subs.get_mut(&(kx.0, kx.1, ky.0, ky.1)) else { continue };
                pair_args(st, x.0, y.0, &mut self.pbuf);
                let (stamp, round, clauses) = (&mut self.stamp, self.round, &self.clauses);
                let (mbind, mtrail, mcands, steps, stats) = (
                    &mut self.mbind,
                    &mut self.mtrail,
                    &mut self.mcands,
                    &mut self.sub_steps,
                    &mut self.stats,
                );
                let mut hit = NONE;
                t.any_generalization(st, &self.pbuf, &mut |d| {
                    if stamp[d as usize] == round {
                        return false;
                    }
                    stamp[d as usize] = round;
                    let dc = &clauses[d as usize];
                    if !may_subsume(dc, lits.len(), weight, mask, fv) {
                        return false;
                    }
                    stats.sub_tests += 1;
                    if subsumes_ordered(st, dc, lits, mbind, mtrail, mcands, steps) {
                        hit = d;
                        return true;
                    }
                    false
                });
                if hit != NONE {
                    self.note_subsumer(hit);
                    return true;
                }
            }
        }
        false
    }

    /// Is `lits` (weight `weight`, mask `mask`, features `fv`) subsumed by an
    /// active clause, a candidate of `by_lit` under one of its literals? Each
    /// is tested once (after `subsumed_recent`).
    fn subsumed_by_lit(&mut self, st: &Store, lits: &[Lit], weight: u32, mask: u64, fv: &[u8; 32]) -> bool {
        let mut hit = NONE;
        'lits: for &(a, s) in lits {
            let pred = st.atoms[a as usize].pred;
            let Some(idx) = self.by_lit.get_mut(&(pred, s)) else { continue };
            self.cand.clear();
            idx.generalizations(st, &st.atoms[a as usize].args, &mut self.cand);
            for &d in &self.cand {
                if self.stamp[d as usize] == self.round {
                    continue;
                }
                self.stamp[d as usize] = self.round;
                let dc = &self.clauses[d as usize];
                if !may_subsume(dc, lits.len(), weight, mask, fv) {
                    continue;
                }
                self.stats.sub_tests += 1;
                if subsumes_ordered(
                    st,
                    dc,
                    lits,
                    &mut self.mbind,
                    &mut self.mtrail,
                    &mut self.mcands,
                    &mut self.sub_steps,
                ) {
                    hit = d;
                    break 'lits;
                }
            }
        }
        if hit != NONE {
            self.note_subsumer(hit);
            return true;
        }
        false
    }

    /// Is `lits` subsumed by one of the recent subsumers? Starts a round of
    /// stamps: each candidate is tested once per new clause.
    fn subsumed_recent(&mut self, st: &Store, lits: &[Lit], weight: u32, mask: u64, fv: &[u8; 32]) -> bool {
        self.round = self.round.wrapping_add(1);
        self.stamp.resize(self.clauses.len(), 0);
        for r in 0..self.recent.len() {
            let d = self.recent[r];
            self.stamp[d as usize] = self.round;
            let dc = &self.clauses[d as usize];
            if !may_subsume(dc, lits.len(), weight, mask, fv) {
                continue;
            }
            self.stats.sub_tests += 1;
            if subsumes_ordered(
                st,
                dc,
                lits,
                &mut self.mbind,
                &mut self.mtrail,
                &mut self.mcands,
                &mut self.sub_steps,
            ) {
                self.recent[..=r].rotate_right(1);
                return true;
            }
        }
        false
    }

    /// Clause `d` subsumed a new clause: it goes first among the recent
    /// subsumers.
    fn note_subsumer(&mut self, d: u32) {
        if self.recent.len() < RECENT {
            self.recent.push(d);
        } else {
            *self.recent.last_mut().unwrap() = d;
        }
        let k = self.recent.len() - 1;
        self.recent[..=k].rotate_right(1);
    }
}

/// A literal's predicate and sign: the order of the two literals of a key
/// in `sub2` and `subs`.
fn lit_key(st: &Store, (a, s): Lit) -> (SymId, bool) {
    (st.atoms[a as usize].pred, s)
}

/// The argument lists of atoms `a` and `b`, one after the other, into
/// `out`: a key of `sub2` or `subs`.
fn pair_args(st: &Store, a: AtomId, b: AtomId, out: &mut Vec<TermId>) {
    out.clear();
    out.extend_from_slice(&st.atoms[a as usize].args);
    out.extend_from_slice(&st.atoms[b as usize].args);
}

/// The prefilters: can clause `d` subsume a clause of `n` literals, of
/// weight `weight`, mask `mask` and features `fv`?
fn may_subsume(d: &Clause, n: usize, weight: u32, mask: u64, fv: &[u8; 32]) -> bool {
    d.weight <= weight
        && d.lits.len() <= n
        && d.mask & !mask == 0
        && d.fv.iter().zip(fv.iter()).all(|(x, y)| x <= y)
}

/// Does clause `d` subsume the literals `c`: does some substitution map the
/// literals of `d` to different literals of `c`? Each literal of `d` first
/// gets the literals of `c` it matches on its own; the search then binds the
/// literals with the fewest such matches first.
fn subsumes_ordered(
    st: &Store,
    d: &Clause,
    c: &[Lit],
    bind: &mut Vec<Option<TermId>>,
    trail: &mut Vec<u32>,
    cands: &mut Vec<(u64, u8)>,
    steps: &mut usize,
) -> bool {
    #[allow(clippy::too_many_arguments)]
    fn go(
        st: &Store,
        d: &Clause,
        c: &[Lit],
        cands: &[(u64, u8)],
        k: usize,
        used: u64,
        bind: &mut [Option<TermId>],
        trail: &mut Vec<u32>,
        steps: &mut usize,
    ) -> bool {
        let Some(&(m, j)) = cands.get(k) else { return true };
        let da = d.lits[j as usize].0;
        let mut free = m & !used;
        while free != 0 {
            let i = free.trailing_zeros() as usize;
            free &= free - 1;
            let mark = trail.len();
            *steps += 1;
            if match_atom(st, da, c[i].0, bind, trail)
                && go(st, d, c, cands, k + 1, used | 1 << i, bind, trail, steps)
            {
                return true;
            }
            undo(bind, trail, mark);
        }
        false
    }
    if d.lits.len() > c.len() || c.len() > 64 {
        return false;
    }
    bind.clear();
    bind.resize(d.nvars as usize, None);
    trail.clear();
    cands.clear();
    for (j, &(da, ds)) in d.lits.iter().enumerate() {
        let mut m = 0u64;
        for (i, &(ca, cs)) in c.iter().enumerate() {
            if cs == ds {
                *steps += 1;
                if match_atom(st, da, ca, bind, trail) {
                    m |= 1 << i;
                }
                undo(bind, trail, 0);
            }
        }
        if m == 0 {
            return false;
        }
        cands.push((m, j as u8));
    }
    cands.sort_unstable_by_key(|&(m, _)| m.count_ones());
    go(st, d, c, cands, 0, 0, bind, trail, steps)
}
