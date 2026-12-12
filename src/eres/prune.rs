//! Input clauses left out before the search (see `crate::prune`).

use super::Eres;
use crate::clausify::Lit;
use crate::prune;
use crate::store::Store;
use std::time::Instant;

impl Eres {
    /// Leave out input clauses, as the settings say, before the first
    /// pick: they are dead, and never given. The clauses so far are the
    /// input clauses; `fixed[c]`: clause `c` stays (an axiom of εpic's
    /// own), as the definitions do. Nothing is left out when the search
    /// makes lambda terms (`pattern`): their definitions, made later, may
    /// have any predicate with either sign, and need what was left out.
    pub(super) fn prune(&mut self, st: &mut Store, fixed: &[bool]) {
        if self.abstraction.is_some() {
            return;
        }
        let t0 = Instant::now();
        let n = fixed.len();
        let fixed: Vec<bool> = (0..n).map(|c| fixed[c] || self.clauses[c].definition).collect();
        let clauses: Vec<&[Lit]> = self.clauses[..n].iter().map(|c| &c.lits[..]).collect();
        let mut out = vec![false; n];
        if self.opts.pure {
            self.stats.pure = prune::pure(st, &clauses, &fixed, &mut out);
        }
        // equality is not a predicate that a model may flip
        if self.opts.bce && self.eq.is_none() {
            self.stats.blocked = prune::blocked(st, &clauses, &fixed, &mut out);
        }
        if self.opts.semf {
            self.stats.filtered = prune::semantic(st, &clauses, &fixed, &mut out);
        }
        for (c, _) in out.iter().enumerate().filter(|x| *x.1) {
            self.clauses[c].dead = true;
            self.clauses[c].active = true; // not to be picked
        }
        let clauses = &self.clauses;
        self.inputs_left.retain(|&c| !clauses[c as usize].dead);
        self.stats.us_prune = t0.elapsed().as_micros() as u64;
    }
}
