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
//! the pairs grow as the square of its length. A new clause of one or two
//! literals asks those exact trees alone, without the last subsumers: only
//! a unit or two-literal clause can subsume it, and the trees hold them
//! all.
//!
//! With `idx=fv`, a new clause of more than `PAIR_MAX` literals asks a
//! feature vector index instead of that tree by one literal (`FvIndex`):
//! the active clauses whose literal counts by predicate and sign and
//! symbol counts are at most its own, in one walk of a trie. Either way
//! every active clause that subsumes the new clause is tested, so the
//! answer, and the search, are the same.
//!
//! Also subsumption resolution (`fsr`), with the same matcher, and
//! condensation (`cond`), a clause subsumed by an instance of itself.
//! Backward subsumption (`bs`) deletes the active clauses that a clause
//! subsumes when it becomes active, and backward subsumption resolution
//! (`bsr`) cuts a literal from them; the waiting ones stay, unindexed.

use super::*;
use crate::index::fvtree::FvTree;
use crate::rewrite::{Premise, tidy};
use crate::store::TermNode;
use crate::subsume::undo;
use std::cmp::Reverse;

/// How many recent subsumers are tested first.
const RECENT: usize = 8;

/// The most literal matches the search for a condensation of one clause
/// makes: it may try every map of the literals into themselves.
const COND_STEPS: u32 = 2000;

/// New clauses of at most this many literals look for subsumers by pairs
/// of their literals, longer ones by single literals: the pairs grow as the
/// square of the length.
const PAIR_MAX: usize = 6;

/// A full subsumption test is hard (`sub_hard`) when its search, once each
/// literal has the literals it matches, takes more than this many matches.
const HARD: usize = 1000;

/// The most features of `idx=fv`. A constant of speed only: any set of
/// features gives the same answers.
const FV_MAX: usize = 1024;

/// The full test never finds a clause of more literals subsumed
/// (`literal_matches`), so the index of `idx=fv` leaves such clauses out.
const FV_LITS: usize = 64;

/// No feature (`FvIndex`).
const NO: u16 = u16::MAX;

/// The feature vector index of `idx=fv`: the active clauses by their
/// features, and the buffers of a query. The features are chosen from the
/// input clauses, before anything is indexed: one per predicate and sign,
/// the literals of that predicate and sign, then one per symbol that heads
/// a term (epsilon symbols too), its occurrences; each group rarest first
/// (in the fewest input clauses), so that the trie branches on rare
/// features near its root; at most `FV_MAX` in all. If `D` subsumes `C`,
/// no feature of `D` is above that of `C`: the literals of `D` go to
/// distinct literals of `C` of the same predicate and sign, and a
/// substitution only adds symbols. A predicate or symbol made later (a
/// name, `bot`) is no feature, which keeps that true. The number of
/// literals is no feature: a walk would visit every length below the
/// query's, and the prefilters see it (`may_subsume`).
pub(super) struct FvIndex {
    /// By predicate: the features of its negative and positive literals.
    pred: Vec<[u16; 2]>,
    /// By symbol: the feature of its occurrences.
    sym: Vec<u16>,
    tree: FvTree,
    /// The features of one clause: dense (one per feature, all 0 between
    /// clauses), those not 0 (increasing), and sparse, as the trie keeps
    /// them.
    q: Vec<u8>,
    nz: Vec<u16>,
    sparse: Vec<(u16, u8)>,
}

impl FvIndex {
    /// The index, empty, with its features chosen from the clauses `input`.
    pub(super) fn new(st: &Store, input: &[Clause]) -> Self {
        fn heads(st: &Store, t: TermId, out: &mut Vec<(SymId, u8)>) {
            if let TermNode::App(f, args) = &st.terms[t as usize].node {
                out.push((*f, 2));
                for &a in args.iter() {
                    heads(st, a, out);
                }
            }
        }
        // per predicate and sign, and per symbol: in how many clauses
        let n = st.syms.len();
        let (mut preds, mut syms) = (vec![[0u32; 2]; n], vec![0u32; n]);
        let mut keys = Vec::new();
        for x in input {
            keys.clear();
            for &(a, s) in x.lits.iter() {
                let info = &st.atoms[a as usize];
                keys.push((info.pred, s as u8));
                for &t in info.args.iter() {
                    heads(st, t, &mut keys);
                }
            }
            keys.sort_unstable();
            keys.dedup();
            for &(f, k) in &keys {
                match k {
                    2 => syms[f as usize] += 1,
                    s => preds[f as usize][s as usize] += 1,
                }
            }
        }
        let mut order: Vec<(u32, u32, usize)> = Vec::new();
        for (p, c) in preds.iter().enumerate() {
            order.extend((0..2).filter(|&s| c[s] > 0).map(|s| (c[s], p as u32, s)));
        }
        order.sort_unstable();
        let start = order.len();
        order.extend(syms.iter().enumerate().filter(|e| *e.1 > 0).map(|(f, &c)| (c, f as u32, 2)));
        order[start..].sort_unstable();
        let (mut pred, mut sym) = (vec![[NO; 2]; n], vec![NO; n]);
        for (g, &(_, f, k)) in order.iter().take(FV_MAX).enumerate() {
            match k {
                2 => sym[f as usize] = g as u16,
                s => pred[f as usize][s] = g as u16,
            }
        }
        let features = order.len().min(FV_MAX);
        FvIndex { pred, sym, tree: FvTree::new(), q: vec![0; features], nz: Vec::new(), sparse: Vec::new() }
    }

    /// Empties the trie (the features stay).
    pub(super) fn clear(&mut self) {
        self.tree.clear();
    }

    /// The features of the literals `lits` into `q` and `nz`.
    fn fill(&mut self, st: &Store, lits: &[Lit]) {
        fn bump(q: &mut [u8], nz: &mut Vec<u16>, g: u16) {
            if q[g as usize] == 0 {
                nz.push(g);
            }
            q[g as usize] = q[g as usize].saturating_add(1);
        }
        fn term(st: &Store, sym: &[u16], t: TermId, q: &mut [u8], nz: &mut Vec<u16>) {
            if let TermNode::App(f, args) = &st.terms[t as usize].node {
                if let Some(&g) = sym.get(*f as usize)
                    && g != NO
                {
                    bump(q, nz, g);
                }
                for &a in args.iter() {
                    term(st, sym, a, q, nz);
                }
            }
        }
        let (q, nz) = (&mut self.q, &mut self.nz);
        for &(a, s) in lits {
            let info = &st.atoms[a as usize];
            if let Some(p) = self.pred.get(info.pred as usize)
                && p[s as usize] != NO
            {
                bump(q, nz, p[s as usize]);
            }
            for &t in info.args.iter() {
                term(st, &self.sym, t, q, nz);
            }
        }
        nz.sort_unstable();
    }

    /// Sets `q` and `nz` back to 0 after a clause.
    fn clean(&mut self) {
        for &g in &self.nz {
            self.q[g as usize] = 0;
        }
        self.nz.clear();
    }

    /// Indexes clause `c`, of literals `lits`.
    fn insert(&mut self, st: &Store, lits: &[Lit], c: u32) {
        self.fill(st, lits);
        self.sparse.clear();
        self.sparse.extend(self.nz.iter().map(|&g| (g, self.q[g as usize])));
        self.clean();
        self.tree.insert(&self.sparse, c);
    }
}

impl Eres {
    /// Indexes clause `c` for forward subsumption of new clauses: in
    /// `by_lit`, and in `sub1`, `sub2` or `subs`; with `idx=fv`, also in
    /// the feature vector index.
    pub(super) fn index_subsumer(&mut self, st: &Store, c: u32) {
        let (id, lits) = (c, self.clauses[c as usize].lits.clone());
        if let Some(x) = &mut self.fv_index
            && lits.len() <= FV_LITS
        {
            x.insert(st, &lits, id);
        }
        let mut by: Vec<Lit> = lits.to_vec();
        by.sort_by_key(|&(a, s)| {
            let q = self.queries.get(&(st.atoms[a as usize].pred, s)).copied().unwrap_or(0);
            (Reverse(lit_weight(st, a)), q)
        });
        let key = st.atoms[by[0].0 as usize].pred;
        self.by_lit
            .entry((key, by[0].1))
            .or_insert_with(|| DTree::with_large(crate::under::index_large(st)))
            .insert(st, &st.atoms[by[0].0 as usize].args, id);
        if lits.len() == 1 {
            let (a, s) = lits[0];
            let info = &st.atoms[a as usize];
            let tree = self
                .sub1
                .entry((info.pred, s))
                .or_insert_with(|| PDTree::with_large(crate::under::index_large(st)));
            tree.insert(st, &info.args, id);
            if let Some([x, y]) = self.sides(st, a) {
                self.sub1
                    .entry((st.atoms[a as usize].pred, s))
                    .or_insert_with(|| PDTree::with_large(crate::under::index_large(st)))
                    .insert(st, &[y, x], id);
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
            trees
                .entry((kx.0, kx.1, ky.0, ky.1))
                .or_insert_with(|| PDTree::with_large(crate::under::index_large(st)))
                .insert(st, &args, id);
        }
    }

    /// Is `lits` (weight `weight`, mask `mask`, features `fv`) subsumed by
    /// an indexed clause? With `avatar`, by one that may simplify a clause
    /// that depends on the parts `under` (`usable`).
    pub(super) fn forward_subsumed(
        &mut self,
        st: &Store,
        lits: &[Lit],
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
        under: Option<&[u32]>,
    ) -> bool {
        // only a clause of at most as many literals subsumes it, and the
        // trees of units and pairs, exact, hold every such active clause:
        // what `recent` finds, they find
        if lits.len() <= 2 {
            return self.subsumed_short(st, lits, under);
        }
        self.subsumed_recent(st, lits, weight, mask, fv, under)
            || if lits.len() <= PAIR_MAX {
                self.subsumed_short(st, lits, under)
                    || lits.len() >= 3 && self.subsumed_by_pairs(st, lits, weight, mask, fv, under)
            } else if self.fv_index.is_some() {
                self.subsumed_by_fv(st, lits, weight, mask, fv, under)
            } else {
                self.subsumed_by_lit(st, lits, weight, mask, fv, under)
            }
    }

    /// Is `lits` subsumed by an active unit clause or two-literal clause?
    fn subsumed_short(&mut self, st: &Store, lits: &[Lit], under: Option<&[u32]>) -> bool {
        let clauses = &self.clauses;
        for &(a, s) in lits {
            let info = &st.atoms[a as usize];
            if let Some(t) = self.sub1.get_mut(&(info.pred, s)) {
                let mut hit = NONE;
                if t.any_generalization(st, &info.args, &mut |d| {
                    hit = d;
                    usable(&clauses[d as usize], under)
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
                    usable(&clauses[d as usize], under)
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
    fn subsumed_by_pairs(
        &mut self,
        st: &Store,
        lits: &[Lit],
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
        under: Option<&[u32]>,
    ) -> bool {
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
                let (mbind, mtrail, mcands, stats) =
                    (&mut self.mbind, &mut self.mtrail, &mut self.mcands, &mut self.stats);
                let mut hit = NONE;
                t.any_generalization(st, &self.pbuf, &mut |d| {
                    stats.sub_cands += 1;
                    if stamp[d as usize] == round {
                        return false;
                    }
                    stamp[d as usize] = round;
                    let dc = &clauses[d as usize];
                    if !may_subsume(dc, lits.len(), weight, mask, fv) || !usable(dc, under) {
                        return false;
                    }
                    if subsumes_ordered(st, dc, lits, mbind, mtrail, mcands, stats) {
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
    /// active clause, one that the feature vector index (`idx=fv`) holds
    /// with no feature above that of `lits`? Each is tested once (after
    /// `subsumed_recent`). Like `subsumed_by_lit`, it sees the unit clauses
    /// and two-literal clauses too, through the same full test.
    fn subsumed_by_fv(
        &mut self,
        st: &Store,
        lits: &[Lit],
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
        under: Option<&[u32]>,
    ) -> bool {
        let Some(x) = &mut self.fv_index else { return false };
        if lits.len() > FV_LITS {
            return false;
        }
        x.fill(st, lits);
        let (stamp, round, clauses) = (&mut self.stamp, self.round, &self.clauses);
        let (mbind, mtrail, mcands, stats) =
            (&mut self.mbind, &mut self.mtrail, &mut self.mcands, &mut self.stats);
        let mut hit = NONE;
        x.tree.any_leq(&x.q, &x.nz, &mut |d| {
            stats.sub_cands += 1;
            if stamp[d as usize] == round {
                return false;
            }
            stamp[d as usize] = round;
            let dc = &clauses[d as usize];
            if !may_subsume(dc, lits.len(), weight, mask, fv) || !usable(dc, under) {
                return false;
            }
            if subsumes_ordered(st, dc, lits, mbind, mtrail, mcands, stats) {
                hit = d;
                return true;
            }
            false
        });
        x.clean();
        if hit != NONE {
            self.note_subsumer(hit);
            return true;
        }
        false
    }

    /// Is `lits` (weight `weight`, mask `mask`, features `fv`) subsumed by an
    /// active clause, a candidate of `by_lit` under one of its literals? Each
    /// is tested once (after `subsumed_recent`).
    fn subsumed_by_lit(
        &mut self,
        st: &Store,
        lits: &[Lit],
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
        under: Option<&[u32]>,
    ) -> bool {
        let mut hit = NONE;
        'lits: for &(a, s) in lits {
            let pred = st.atoms[a as usize].pred;
            let Some(idx) = self.by_lit.get_mut(&(pred, s)) else { continue };
            self.cand.clear();
            idx.generalizations(st, &st.atoms[a as usize].args, &mut self.cand);
            self.stats.sub_cands += self.cand.len() as u64;
            for &d in &self.cand {
                if self.stamp[d as usize] == self.round {
                    continue;
                }
                self.stamp[d as usize] = self.round;
                let dc = &self.clauses[d as usize];
                if !may_subsume(dc, lits.len(), weight, mask, fv) || !usable(dc, under) {
                    continue;
                }
                if subsumes_ordered(
                    st,
                    dc,
                    lits,
                    &mut self.mbind,
                    &mut self.mtrail,
                    &mut self.mcands,
                    &mut self.stats,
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
    fn subsumed_recent(
        &mut self,
        st: &Store,
        lits: &[Lit],
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
        under: Option<&[u32]>,
    ) -> bool {
        self.round = self.round.wrapping_add(1);
        self.stamp.resize(self.clauses.len(), 0);
        for r in 0..self.recent.len() {
            let d = self.recent[r];
            self.stamp[d as usize] = self.round;
            let dc = &self.clauses[d as usize];
            if !may_subsume(dc, lits.len(), weight, mask, fv) || !usable(dc, under) {
                continue;
            }
            self.stats.sub_recent += 1;
            if subsumes_ordered(
                st,
                dc,
                lits,
                &mut self.mbind,
                &mut self.mtrail,
                &mut self.mcands,
                &mut self.stats,
            ) {
                self.recent[..=r].rotate_right(1);
                return true;
            }
        }
        false
    }

    /// Forward subsumption resolution (`fsr`): a literal `L` of `lits` that
    /// an active clause `D` resolves away, as `D s` lies in `lits` with `L`
    /// complemented. Then `lits` without `L` follows from `lits` and `D s`
    /// by one resolution step, so `D` at the values of its variables
    /// (`bot` for those `s` leaves unbound) is a premise. Returns the
    /// index of `L` and that premise. Unit clauses `D` are left to unit
    /// deletion. The candidates are the clauses of `by_lit` under a literal
    /// more general than a literal of `lits` or than its complement: every
    /// clause is there under one of its literals, which `s` maps into
    /// `lits` with one literal complemented. The test is `cut`. With
    /// `avatar`, only clauses that may simplify a clause that depends on
    /// the parts `under` (`usable`).
    pub(super) fn resolved_literal(
        &mut self,
        st: &Store,
        lits: &[Lit],
        under: Option<&[u32]>,
    ) -> Option<(usize, Premise)> {
        let n = lits.len();
        if !(2..=64).contains(&n) {
            return None;
        }
        self.round = self.round.wrapping_add(1);
        self.stamp.resize(self.clauses.len(), 0);
        let mut found = Vec::new();
        for &(a, s) in lits {
            let pred = st.atoms[a as usize].pred;
            for sign in [s, !s] {
                let Some(idx) = self.by_lit.get_mut(&(pred, sign)) else { continue };
                self.cand.clear();
                idx.generalizations(st, &st.atoms[a as usize].args, &mut self.cand);
                self.stats.sub_cands += self.cand.len() as u64;
                for &d in &self.cand {
                    if self.stamp[d as usize] != self.round && self.clauses[d as usize].lits.len() >= 2 {
                        self.stamp[d as usize] = self.round;
                        found.push(d);
                    }
                }
            }
        }
        if found.is_empty() {
            return None;
        }
        let weight = clause_weight(st, lits);
        let mask = either_sign(clause_mask(st, lits));
        let fv = features(st, lits);
        let mut both = Vec::new();
        for &d in &found {
            let dc = &self.clauses[d as usize];
            if !may_cut(dc, n, weight, mask, &fv) || !usable(dc, under) {
                continue;
            }
            let (bind, trail, cands) = (&mut self.mbind, &mut self.mtrail, &mut self.mcands);
            match cut(st, dc, lits, bind, trail, cands, &mut both, &mut self.stats) {
                Cut::No => {}
                // `D s` lies in `lits` itself: forward subsumption deletes
                // the whole clause, so do not cut it here one literal at a
                // time
                Cut::Subsumes => return None,
                Cut::Literal(k) => {
                    let bot = self.bot;
                    return Some((k, (d, self.mbind.iter().map(|b| b.unwrap_or(bot)).collect())));
                }
            }
        }
        None
    }

    /// Condensation (`cond`): if a substitution `s` maps a literal of
    /// `lits` onto another one and every literal of `lits` onto a literal
    /// of `lits`, with fewer literals in all, `lits` becomes `lits s`
    /// (which subsumes it) and the values in `pv` get `s` too: `lits s`
    /// follows from the same premises at those values. Is there one?
    pub(super) fn condense(&mut self, st: &mut Store, lits: &mut Vec<Lit>, pv: &mut [Premise]) -> bool {
        if !self.condensation(st, lits) {
            return false;
        }
        let bind = &self.mbind;
        let env = |v: u32| bind.get(v as usize).copied().flatten();
        let mut memo = FxHashMap::default();
        for l in lits.iter_mut() {
            l.0 = st.subst_atom(l.0, &env, &mut memo);
        }
        let tautology = tidy(lits);
        debug_assert!(!tautology, "a condensation is a subset of the clause");
        for (_, vals) in pv.iter_mut() {
            for t in vals.iter_mut() {
                *t = st.subst_term(*t, &env, &mut memo);
            }
        }
        true
    }

    /// The substitution of a condensation of `lits`, into `mbind` (over
    /// the variables of `lits`; unbound ones stay). `lits s` is a proper
    /// part of `lits` exactly when it leaves out some literal `L`: so for
    /// each `L` that matches another literal, the search maps every
    /// literal onto a literal other than `L`, as subsumption of `lits`
    /// without `L` by `lits` would (but two literals may go onto one).
    /// Each literal first gets the literals it matches on its own; the
    /// search takes those with the fewest first, and tries a literal onto
    /// itself first. At most `COND_STEPS` matches.
    fn condensation(&mut self, st: &Store, lits: &[Lit]) -> bool {
        let n = lits.len();
        if !(2..=64).contains(&n) {
            return false;
        }
        let mut vars = Vec::new();
        for &(a, _) in lits {
            for &t in st.atoms[a as usize].args.iter() {
                vars_of(st, t, &mut vars);
            }
        }
        let nv = vars.iter().max().map_or(0, |&v| v as usize + 1);
        let (bind, trail, cands) = (&mut self.mbind, &mut self.mtrail, &mut self.mcands);
        bind.clear();
        bind.resize(nv, None);
        trail.clear();
        cands.clear();
        // the literals that match another one: those that may be left out
        let mut movable = 0u64;
        for (k, &(a, s)) in lits.iter().enumerate() {
            let mut m = 1u64 << k;
            for (l, &(b, t)) in lits.iter().enumerate() {
                if l != k && t == s && match_atom(st, a, b, bind, trail) {
                    m |= 1 << l;
                }
                undo(bind, trail, 0);
            }
            if m != 1 << k {
                movable |= 1 << k;
            }
            cands.push((m, k as u8));
        }
        cands.sort_unstable_by_key(|&(m, _)| m.count_ones());
        let mut budget = COND_STEPS;
        while movable != 0 {
            let i = movable.trailing_zeros();
            movable &= movable - 1;
            undo(bind, trail, 0);
            if condense_rest(st, lits, cands, !(1 << i), 0, bind, trail, &mut budget) {
                return true;
            }
            if budget == 0 {
                return false;
            }
        }
        false
    }

    /// Backward simplification by clause `g`, which becomes active and is
    /// made: backward subsumption (with `bs`), then subsumption resolution
    /// (with `bsr`); then `g` joins `back`. An active clause `C` that `g`
    /// resolves a literal away from is dead, and `C` without it is a new
    /// clause from `C` at its own variables and `g` at its values. Returns
    /// how many clauses it deleted and how many it cut.
    pub(super) fn backward(&mut self, st: &mut Store, g: u32, bs: bool, bsr: bool) -> (usize, usize) {
        let t0 = Instant::now();
        let subsumed = if bs { self.backward_subsume(st, g) } else { 0 };
        let cuts = if bsr { self.backward_cuts(st, g) } else { Vec::new() };
        let ncuts = cuts.len();
        for &(a, s) in self.clauses[g as usize].lits.iter() {
            let e = self
                .back
                .entry(lit_key(st, (a, s)))
                .or_insert_with(|| (0, DTree::with_large(crate::under::index_large(st))));
            e.0 += 1;
            e.1.insert(st, &st.atoms[a as usize].args, g);
        }
        self.stats.us_subsume += t0.elapsed().as_micros() as u64;
        for (c, k, vals) in cuts {
            self.clauses[c as usize].dead = true;
            // before `C` without the literal is derived: not one of them
            self.kill_orphans(c);
            let n = self.clauses[c as usize].nvars;
            let mut lits = self.clauses[c as usize].lits.to_vec();
            lits.remove(k);
            let mut pv: Vec<Premise> = vec![(c, (0..n).map(|j| st.var(j)).collect()), (g, vals)];
            let n = renumber(st, &mut lits, &mut pv);
            self.derive(st, lits, pv, n);
        }
        (subsumed, ncuts)
    }

    /// Orphan deletion (`orphans`): active clause `c` was deleted by a
    /// backward simplification, so the waiting clauses inferred from it go
    /// too. The clause that replaces it (or subsumes it) infers them again
    /// if need be. Those already active stay. Deletion only.
    pub(super) fn kill_orphans(&mut self, c: u32) {
        let Some(kids) = self.children.remove(&c) else { return };
        for k in kids {
            let x = &mut self.clauses[k as usize];
            if !x.active && !x.dead {
                x.dead = true;
                x.active = true; // not to be picked
                self.stats.orphans += 1;
            }
        }
    }

    /// The clauses of `back` with a literal that may be an instance of a
    /// literal `M` of clause `g` of the same sign (with `either`, of
    /// either sign), each once. `M` is one whose predicate and sign (or
    /// signs) have the fewest entries, the heaviest of those.
    fn back_candidates(&mut self, st: &Store, g: u32, either: bool) -> Vec<u32> {
        let signs = |s: bool| [s, !s].into_iter().take(1 + either as usize);
        let entries = |&(a, s): &Lit| -> usize {
            let p = st.atoms[a as usize].pred;
            signs(s).map(|t| self.back.get(&(p, t)).map_or(0, |b| b.0)).sum()
        };
        let lits = &self.clauses[g as usize].lits;
        let &(qa, qs) = lits.iter().min_by_key(|l| (entries(l), Reverse(lit_weight(st, l.0)))).unwrap();
        let mut cands = Vec::new();
        for s in signs(qs) {
            if let Some((_, idx)) = self.back.get_mut(&(st.atoms[qa as usize].pred, s)) {
                idx.instances(st, &st.atoms[qa as usize].args, &mut cands);
            }
        }
        self.stats.sub_cands += cands.len() as u64;
        // a clause may be there under several literals
        self.round = self.round.wrapping_add(1);
        self.stamp.resize(self.clauses.len(), 0);
        let (stamp, round) = (&mut self.stamp, self.round);
        cands.retain(|&c| std::mem::replace(&mut stamp[c as usize], round) != round);
        cands
    }

    /// Backward subsumption (`bs`): clause `g`, which becomes active, kills
    /// the active clauses it subsumes (definitions stay). Each literal of
    /// `g` goes to an instance in such a clause, of the same sign.
    /// Deletion only: no justification. Returns how many it kills.
    fn backward_subsume(&mut self, st: &Store, g: u32) -> usize {
        let cands = self.back_candidates(st, g, false);
        let d = &self.clauses[g as usize];
        let avatar = self.avatar.is_some();
        let mut victims = Vec::new();
        for c in cands {
            let x = &self.clauses[c as usize];
            if x.dead
                || x.definition
                || !may_subsume(d, x.lits.len(), x.weight, x.mask, &x.fv)
                || avatar && !usable(d, Some(&x.deps))
            {
                continue;
            }
            if subsumes_ordered(
                st,
                d,
                &x.lits,
                &mut self.mbind,
                &mut self.mtrail,
                &mut self.mcands,
                &mut self.stats,
            ) {
                victims.push(c);
            }
        }
        for &c in &victims {
            self.clauses[c as usize].dead = true;
            self.kill_orphans(c);
        }
        victims.len()
    }

    /// Backward subsumption resolution (`bsr`): the active clauses `C`
    /// (not definitions) that clause `g`, which becomes active, resolves a
    /// literal `L` away from, as `g s` lies in `C` with `L` complemented
    /// (and not in `C`): each with the index of `L` and the values of the
    /// variables of `g` under `s`, over those of `C` (`bot` for those `s`
    /// leaves unbound). Each literal of `g` goes to an instance in `C`, of
    /// either sign.
    fn backward_cuts(&mut self, st: &Store, g: u32) -> Vec<(u32, usize, Box<[TermId]>)> {
        if self.clauses[g as usize].lits.len() > 64 {
            return Vec::new();
        }
        let cands = self.back_candidates(st, g, true);
        let d = &self.clauses[g as usize];
        let (bot, avatar) = (self.bot, self.avatar.is_some());
        let mut both = Vec::new();
        let mut out = Vec::new();
        for c in cands {
            let x = &self.clauses[c as usize];
            if x.dead
                || x.definition
                || x.lits.len() > 64
                || !may_cut(d, x.lits.len(), x.weight, either_sign(x.mask), &x.fv)
                || avatar && !usable(d, Some(&x.deps))
            {
                continue;
            }
            let (bind, trail, cands) = (&mut self.mbind, &mut self.mtrail, &mut self.mcands);
            if let Cut::Literal(k) = cut(st, d, &x.lits, bind, trail, cands, &mut both, &mut self.stats) {
                out.push((c, k, self.mbind.iter().map(|b| b.unwrap_or(bot)).collect()));
            }
        }
        out
    }

    /// Clause `d` subsumed a new clause: it goes first among the recent
    /// subsumers, once (a tree may find one that is there already).
    fn note_subsumer(&mut self, d: u32) {
        let k = match self.recent.iter().position(|&r| r == d) {
            Some(k) => k,
            None if self.recent.len() < RECENT => {
                self.recent.push(d);
                self.recent.len() - 1
            }
            None => {
                *self.recent.last_mut().unwrap() = d;
                RECENT - 1
            }
        };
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

/// The prefilters of subsumption resolution: can clause `d` subsume a
/// clause of `n` literals, of weight `weight` and features `fv`, with one
/// literal complemented? `mask` is the mask of the clause with every
/// literal of either sign (`either_sign`). The complemented literal adds
/// one to one bucket of literal counts (0-15) and takes one from another;
/// the symbol counts (16-31) stay.
fn may_cut(d: &Clause, n: usize, weight: u32, mask: u64, fv: &[u8; 32]) -> bool {
    let over: u32 = (0..16).map(|b| d.fv[b].saturating_sub(fv[b]) as u32).sum();
    d.weight <= weight
        && d.lits.len() <= n
        && d.mask & !mask == 0
        && over <= 1
        && (16..32).all(|b| d.fv[b] <= fv[b])
}

/// The mask of a clause (`clause_mask`) with its literals of either sign:
/// the two signs of a predicate are neighbouring bits of the low half.
fn either_sign(mask: u64) -> u64 {
    const EVEN: u64 = 0x5555_5555;
    mask | (mask & EVEN) << 1 | (mask >> 1) & EVEN
}

/// What `cut` finds.
enum Cut {
    No,
    /// `D s` lies in the clause itself: `D` subsumes it.
    Subsumes,
    /// `D s` lies in the clause with this literal complemented, and not in
    /// the clause: it goes. `s` is left in the bindings.
    Literal(usize),
}

/// Subsumption resolution of the literals `c` (at most 64) by clause `d`.
/// Each literal of `d` is matched once against every literal of `c`, with
/// either sign; only the literals of `c` that some literal of `d` matches
/// complemented are then tried, by the search of `subsumes_ordered`, each
/// a full test counted in `stats`.
#[allow(clippy::too_many_arguments)]
fn cut(
    st: &Store,
    d: &Clause,
    c: &[Lit],
    bind: &mut Vec<Option<TermId>>,
    trail: &mut Vec<u32>,
    cands: &mut Vec<(u64, u8)>,
    both: &mut Vec<(u64, u64)>,
    stats: &mut Stats,
) -> Cut {
    bind.clear();
    bind.resize(d.nvars as usize, None);
    trail.clear();
    // per literal of `d`: the literals of `c` it matches with its own sign,
    // and those it matches with the other sign
    both.clear();
    let mut cut = 0u64;
    for &(da, ds) in d.lits.iter() {
        let (mut same, mut other) = (0u64, 0u64);
        for (i, &(ca, cs)) in c.iter().enumerate() {
            stats.sub_steps += 1;
            if match_atom(st, da, ca, bind, trail) {
                if cs == ds {
                    same |= 1 << i;
                } else {
                    other |= 1 << i;
                }
            }
            undo(bind, trail, 0);
        }
        if same | other == 0 {
            return Cut::No;
        }
        cut |= other;
        both.push((same, other));
    }
    while cut != 0 {
        let k = cut.trailing_zeros() as usize;
        cut &= cut - 1;
        let bit = 1u64 << k;
        cands.clear();
        for (j, &(same, other)) in both.iter().enumerate() {
            let m = (same & !bit) | (other & bit);
            if m == 0 {
                break;
            }
            cands.push((m, j as u8));
        }
        if cands.len() < both.len() {
            continue;
        }
        cands.sort_unstable_by_key(|&(m, _)| m.count_ones());
        stats.sub_tests += 1;
        if !search(st, &d.lits, c, cands, bind, trail, stats) {
            continue;
        }
        // the variables of `d` are all bound: this only compares
        let (a, s) = c[k];
        if !d.lits.iter().any(|&(da, ds)| ds != s && match_atom(st, da, a, bind, trail)) {
            return Cut::Subsumes;
        }
        return Cut::Literal(k);
    }
    Cut::No
}

/// Does clause `d` subsume the literals `c`: does some substitution map the
/// literals of `d` to different literals of `c`? (`subsumes_lits`.) A full
/// test, counted in `stats`.
fn subsumes_ordered(
    st: &Store,
    d: &Clause,
    c: &[Lit],
    bind: &mut Vec<Option<TermId>>,
    trail: &mut Vec<u32>,
    cands: &mut Vec<(u64, u8)>,
    stats: &mut Stats,
) -> bool {
    stats.sub_tests += 1;
    literal_matches(st, &d.lits, d.nvars, c, bind, trail, cands, &mut stats.sub_steps)
        && search(st, &d.lits, c, cands, bind, trail, stats)
}

/// Do the literals `d`, over the variables `0..nvars`, subsume the literals
/// `c`? Each literal of `d` first gets the literals of `c` it matches on
/// its own; the search then binds the literals with the fewest such
/// matches first.
#[allow(clippy::too_many_arguments)]
pub(super) fn subsumes_lits(
    st: &Store,
    d: &[Lit],
    nvars: u32,
    c: &[Lit],
    bind: &mut Vec<Option<TermId>>,
    trail: &mut Vec<u32>,
    cands: &mut Vec<(u64, u8)>,
    steps: &mut usize,
) -> bool {
    literal_matches(st, d, nvars, c, bind, trail, cands, steps)
        && match_rest(st, d, c, cands, 0, 0, bind, trail, steps)
}

/// The first half of `subsumes_lits`: into `cands`, each literal of `d`
/// with the literals of `c` it matches on its own, fewest first. False if
/// one matches none (or `d` is longer than `c`, or `c` longer than 64).
#[allow(clippy::too_many_arguments)]
fn literal_matches(
    st: &Store,
    d: &[Lit],
    nvars: u32,
    c: &[Lit],
    bind: &mut Vec<Option<TermId>>,
    trail: &mut Vec<u32>,
    cands: &mut Vec<(u64, u8)>,
    steps: &mut usize,
) -> bool {
    if d.len() > c.len() || c.len() > 64 {
        return false;
    }
    bind.clear();
    bind.resize(nvars as usize, None);
    trail.clear();
    cands.clear();
    for (j, &(da, ds)) in d.iter().enumerate() {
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
    true
}

/// The search of a full test (`match_rest` from the start), its matches
/// counted in `stats`: more than `HARD` make it a hard test.
fn search(
    st: &Store,
    d: &[Lit],
    c: &[Lit],
    cands: &[(u64, u8)],
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
    stats: &mut Stats,
) -> bool {
    let mut steps = 0;
    let found = match_rest(st, d, c, cands, 0, 0, bind, trail, &mut steps);
    stats.sub_steps += steps;
    stats.sub_hard += (steps > HARD) as u64;
    found
}

/// The search of `subsumes_ordered`, from its `k`-th literal on: `cands`
/// are the literals of `d` with the literals of `c` each may go to (a bit
/// set), `used` those of `c` taken already.
#[allow(clippy::too_many_arguments)]
fn match_rest(
    st: &Store,
    d: &[Lit],
    c: &[Lit],
    cands: &[(u64, u8)],
    k: usize,
    used: u64,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
    steps: &mut usize,
) -> bool {
    let Some(&(m, j)) = cands.get(k) else { return true };
    let da = d[j as usize].0;
    let mut free = m & !used;
    while free != 0 {
        let i = free.trailing_zeros() as usize;
        free &= free - 1;
        let mark = trail.len();
        *steps += 1;
        if match_atom(st, da, c[i].0, bind, trail)
            && match_rest(st, d, c, cands, k + 1, used | 1 << i, bind, trail, steps)
        {
            return true;
        }
        undo(bind, trail, mark);
    }
    false
}

/// The search of `condensation`, from its `k`-th literal on: `cands` are
/// the literals of `c` with the literals each matches (a bit set), of
/// which those in `onto` may be images.
#[allow(clippy::too_many_arguments)]
fn condense_rest(
    st: &Store,
    c: &[Lit],
    cands: &[(u64, u8)],
    onto: u64,
    k: usize,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
    budget: &mut u32,
) -> bool {
    let Some(&(m, j)) = cands.get(k) else { return true };
    let (a, me) = (c[j as usize].0, 1u64 << j);
    let mut free = m & onto;
    while free != 0 {
        // itself first
        let l = if free & me != 0 { j as usize } else { free.trailing_zeros() as usize };
        free &= !(1 << l);
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let mark = trail.len();
        if match_atom(st, a, c[l].0, bind, trail)
            && condense_rest(st, c, cands, onto, k + 1, bind, trail, budget)
        {
            return true;
        }
        undo(bind, trail, mark);
    }
    false
}
