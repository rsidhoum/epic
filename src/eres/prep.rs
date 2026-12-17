//! The input clauses simplified by each other before the search (`prep`),
//! with the simplifications of the search (`subsume`): forward and backward
//! subsumption, unit deletion, subsumption resolution, condensation.
//!
//! The clauses are taken one by one, the clauses that stay (εpic's own
//! axioms) first, then the shortest, the lightest of those, the simpler
//! clauses made on the way among them: so a unit found late still
//! deletes its complement from most clauses before they are kept, rather
//! than after (taken in their order instead, the units of SYN856-1 cut
//! the same clauses again and again). A clause subsumed by a clause
//! kept so far is left out. Otherwise the kept clauses simplify it as far
//! as they can, and the simpler clause is a derived clause, which waits its
//! turn: its premises are the clause (or its own premises, if it is a
//! derived clause not yet made) and the simplifiers at their values, as in
//! the search. A clause that nothing changes is kept: it is made at once
//! (its own epsilon terms, its justification), as it may be a premise
//! now, and it subsumes or cuts the clauses kept before it, as `bs` and
//! `bsr` do. The indices of the search are used for this, and emptied
//! afterwards: the search starts from nothing active, as without `prep`.
//!
//! Every simpler clause joins the input clauses, which are given first;
//! the clauses deleted or replaced are dead. The definitions of a
//! higher-order problem take no part.

use super::*;
use crate::rewrite::Premise;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

impl Eres {
    /// Simplify the clauses so far, the input clauses and the resolvents of
    /// `pe`, by each other; `fixed[c]`: input clause `c` stays (an axiom
    /// of εpic's own), but simplifies the others.
    pub(super) fn interreduce(&mut self, st: &mut Store, fixed: &[bool]) {
        if self.refuted.is_some() {
            return;
        }
        let t0 = Instant::now();
        let stays = |c: usize| fixed.get(c).copied().unwrap_or(false);
        // the clauses that stay first, then the shortest, the lightest
        let key = |x: &Clause, c: u32| Reverse((!stays(c as usize), x.lits.len(), x.weight, c));
        let mut todo = BinaryHeap::new();
        for (c, x) in self.clauses.iter().enumerate() {
            if !x.dead && !x.definition {
                todo.push(key(x, c as u32));
            }
        }
        self.preprocessing = true;
        while let Some(Reverse((_, _, _, c))) = todo.pop() {
            if self.refuted.is_some() {
                break;
            }
            if self.clauses[c as usize].dead {
                continue;
            }
            let stay = stays(c as usize);
            let x = &self.clauses[c as usize];
            let (lits, weight, mask, fv) = (x.lits.clone(), x.weight, x.mask, x.fv);
            if !stay && self.forward_subsumed(st, &lits, weight, mask, &fv, None) {
                self.clauses[c as usize].dead = true;
                self.stats.prep_subsumed += 1;
                continue;
            }
            let start = self.clauses.len() as u32;
            // a clause too heavy for the search is kept as it is: its
            // simpler versions would be dropped
            let light = weight <= self.opts.max_weight;
            if !stay
                && light
                && let Some((lits, pv, n)) = self.simplified(st, c)
            {
                self.clauses[c as usize].dead = true;
                self.stats.prep_simplified += 1;
                self.derive(st, lits, pv, n);
                todo.extend((start..self.clauses.len() as u32).map(|d| key(&self.clauses[d as usize], d)));
                continue;
            }
            // kept: it simplifies the clauses after it, and those before
            self.make(st, c);
            self.index_subsumer(st, c);
            if lits.len() == 1 {
                let (a, s) = lits[0];
                let pred = st.atoms[a as usize].pred;
                self.units
                    .entry((pred, s))
                    .or_insert_with(|| DTree::with_large(crate::under::index_large(st)))
                    .insert(st, &st.atoms[a as usize].args, c);
            }
            if !stay && light {
                let (subsumed, cut) = self.backward(st, c, true, true);
                self.stats.prep_subsumed += subsumed;
                self.stats.prep_simplified += cut;
                todo.extend((start..self.clauses.len() as u32).map(|d| key(&self.clauses[d as usize], d)));
            }
        }
        self.preprocessing = false;
        for x in &mut self.clauses {
            if x.dead {
                x.active = true; // not to be picked
            }
        }
        let clauses = &self.clauses;
        self.inputs_left.retain(|&c| !clauses[c as usize].dead);
        // the search starts with no active clause
        self.by_lit.clear();
        self.sub1.clear();
        self.sub2.clear();
        self.subs.clear();
        if let Some(x) = &mut self.fv_index {
            x.clear();
        }
        self.units.clear();
        self.back.clear();
        self.recent.clear();
        self.queries.clear();
        self.stats.us_prune += t0.elapsed().as_micros() as u64;
    }

    /// Clause `c` simplified by the kept clauses, by unit deletion,
    /// subsumption resolution and condensation until none applies: its
    /// literals, its premises at the values of its variables (renumbered),
    /// and the number of its variables. The premises are `c` itself, or
    /// its own premises if it is a derived clause not yet made, and the
    /// simplifiers. `None` if nothing applies.
    fn simplified(&mut self, st: &mut Store, c: u32) -> Option<(Vec<Lit>, Vec<Premise>, u32)> {
        let x = &self.clauses[c as usize];
        let mut lits = x.lits.to_vec();
        let n = x.nvars;
        let mut pv: Vec<Premise> = match (&x.origin, &x.just) {
            (Origin::Derived { prem }, None) => prem.to_vec(),
            _ => vec![(c, (0..n).map(|j| st.var(j)).collect())],
        };
        let mut changed = false;
        loop {
            let before = lits.len();
            let mut k = 0;
            while k < lits.len() {
                let (a, s) = lits[k];
                match self.unit_match(st, a, !s, None) {
                    Some(m) => {
                        lits.remove(k);
                        pv.push(m);
                    }
                    None => k += 1,
                }
            }
            while let Some((k, m)) = self.resolved_literal(st, &lits, None) {
                lits.remove(k);
                pv.push(m);
            }
            while self.condense(st, &mut lits, &mut pv) {}
            if lits.len() == before {
                break;
            }
            changed = true;
        }
        if !changed {
            return None;
        }
        let n = renumber(st, &mut lits, &mut pv);
        Some((lits, pv, n))
    }
}
