//! Input clauses left out before the search (see `crate::prune`).

use super::Eres;
use crate::clausify::Lit;
use crate::prune;
use crate::store::Store;

impl Eres {
    /// Leave out input clauses, as the settings say, before the first
    /// pick: they are dead, and never given. The clauses so far are the
    /// input clauses; `fixed[c]`: clause `c` stays (an axiom of εpic's
    /// own), as the definitions do.
    pub(super) fn prune(&mut self, st: &mut Store, fixed: &[bool]) {
        let n = fixed.len();
        let fixed: Vec<bool> = (0..n).map(|c| fixed[c] || self.clauses[c].definition).collect();
        let clauses: Vec<&[Lit]> = self.clauses[..n].iter().map(|c| &c.lits[..]).collect();
        let mut out = vec![false; n];
        if self.opts.pure {
            self.stats.pure = prune::pure(st, &clauses, &fixed, &mut out);
        }
        for (c, _) in out.iter().enumerate().filter(|x| *x.1) {
            self.clauses[c].dead = true;
            self.clauses[c].active = true; // not to be picked
        }
        let clauses = &self.clauses;
        self.inputs_left.retain(|&c| !clauses[c as usize].dead);
    }
}
