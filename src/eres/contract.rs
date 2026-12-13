//! Contraction of the waiting clauses (`contractN`): every N given clauses,
//! the unit clauses made active since the last pass simplify the clauses
//! that wait. Without it a waiting clause meets the units that came after
//! it only when it is picked: it is subsumed then, and with `udel` it loses
//! the literals they delete. A pass does both at once, so that a clause
//! subsumed no longer takes a turn of its queue when it is picked, and a
//! shorter clause waits with its new weight.
//!
//! A clause that a unit subsumes is deleted: no justification is needed.
//! A clause with a literal that a unit deletes is derived again, as
//! `resimplify` does: from its premises at their values (an input clause
//! from itself at the identity), and `derive` deletes the literals with
//! the active units, which are premises with their values. The clause
//! replaced is not made, so it is no premise and its literals are freed,
//! under the rule of `drop_worst`; a made one (input, or made early by
//! `kdel`) stays as it is.

use super::*;

impl Eres {
    /// With `contractN`: is a pass due? N clauses given since the last one,
    /// and no input clause left to give first.
    pub(super) fn contract_due(&self) -> bool {
        let n = self.opts.contract as usize;
        n > 0 && self.stats.given >= self.contracted + n && self.inputs_left.is_empty()
    }

    /// A pass: each clause that waits (numbered below the clauses at the
    /// start) is deleted if a unit clause made active since the last pass
    /// subsumes it, else derived again if one deletes a literal of it.
    /// With `avatar`, only units that may simplify it count (`usable`).
    pub(super) fn contract(&mut self, st: &mut Store) {
        self.contracted = self.stats.given;
        let fresh = std::mem::take(&mut self.fresh);
        if fresh.is_empty() {
            return;
        }
        let t0 = Instant::now();
        self.stats.contract_passes += 1;
        let mut trees: FxHashMap<(SymId, bool), DTree> = FxHashMap::default();
        // the bits of `clause_mask` of their predicates, of either sign
        let mut preds = 0u64;
        for &u in &fresh {
            let (a, s) = self.clauses[u as usize].lits[0];
            let info = &st.atoms[a as usize];
            trees.entry((info.pred, s)).or_insert_with(DTree::new).insert(st, &info.args, u);
            preds |= 3u64 << (info.pred * 2 % 32);
        }
        let end = self.clauses.len() as u32;
        for c in 0..end {
            if self.refuted.is_some() {
                break;
            }
            let x = &self.clauses[c as usize];
            if x.active || x.dead || x.definition || x.mask & preds == 0 {
                continue;
            }
            let deps = self.avatar.is_some().then(|| x.deps.clone());
            let under = deps.as_deref();
            if self.fresh_lit(st, &mut trees, c, false, under) {
                self.kill(c);
                self.free(c);
                self.stats.contract_subsumed += 1;
                continue;
            }
            if !self.fresh_lit(st, &mut trees, c, true, under) {
                continue;
            }
            let x = &self.clauses[c as usize];
            let (n, lits) = (x.nvars, x.lits.to_vec());
            let pv: Vec<Premise> = match &x.origin {
                Origin::Derived { prem } => prem.to_vec(),
                Origin::Input | Origin::Component => vec![(c, self.identity(st, c))],
            };
            self.kill(c);
            self.free(c);
            self.stats.contract_cut += 1;
            self.derive(st, lits, pv, n);
        }
        self.stats.us_contract += t0.elapsed().as_micros() as u64;
    }

    /// Has clause `c` a literal that a unit clause in `trees` of the same
    /// sign (of the other, if `flip`) generalizes, one that may simplify a
    /// clause that depends on the parts `under`? So it subsumes `c` (it
    /// deletes that literal).
    fn fresh_lit(
        &mut self,
        st: &Store,
        trees: &mut FxHashMap<(SymId, bool), DTree>,
        c: u32,
        flip: bool,
        under: Option<&[u32]>,
    ) -> bool {
        for i in 0..self.clauses[c as usize].lits.len() {
            let (a, s) = self.clauses[c as usize].lits[i];
            if self.fresh_unit(st, trees, a, s != flip, under) {
                return true;
            }
        }
        false
    }

    /// Is there a unit clause of sign `s` in `trees` whose atom generalizes
    /// `a` (or its sides swapped, if it is an equation) and that may
    /// simplify a clause that depends on the parts `under`?
    fn fresh_unit(
        &mut self,
        st: &Store,
        trees: &mut FxHashMap<(SymId, bool), DTree>,
        a: AtomId,
        s: bool,
        under: Option<&[u32]>,
    ) -> bool {
        let info = &st.atoms[a as usize];
        let Some(dt) = trees.get_mut(&(info.pred, s)) else { return false };
        let swapped = self.sides(st, a).map(|[x, y]| [y, x]);
        for args in std::iter::once(&info.args[..]).chain(swapped.as_ref().map(|x| &x[..])) {
            self.cand.clear();
            dt.generalizations(st, args, &mut self.cand);
            for &u in &self.cand {
                let x = &self.clauses[u as usize];
                if !usable(x, under) {
                    continue;
                }
                self.mbind.clear();
                self.mbind.resize(x.nvars as usize, None);
                self.mtrail.clear();
                let unit = &st.atoms[x.lits[0].0 as usize];
                let (mbind, mtrail) = (&mut self.mbind, &mut self.mtrail);
                if unit.args.iter().zip(args).all(|(&p, &t)| match_term(st, p, t, mbind, mtrail)) {
                    return true;
                }
            }
        }
        false
    }

    /// Clause `c`, deleted, loses its literals and premises if it is not
    /// made and not an input: then nothing names it (`drop_worst`).
    fn free(&mut self, c: u32) {
        let x = &mut self.clauses[c as usize];
        if x.just.is_none() && !matches!(x.origin, Origin::Input) {
            (x.lits, x.sel) = (Box::new([]), Box::new([]));
            x.origin = Origin::Derived { prem: Box::new([]) };
        }
    }
}
