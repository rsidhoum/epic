//! The choice of the given clause: the queues of the clauses that wait.

use super::{Eres, lit_weight};
use crate::queues::{Crit, Features};
use crate::store::Store;

impl Eres {
    /// Put a kept clause in the queues, its weight raised by `penalty`.
    pub(super) fn enqueue(&mut self, st: &Store, id: u32, penalty: u32) {
        let c = &self.clauses[id as usize];
        let maxlit = match self.queues.uses(Crit::MaxLit) {
            true => c.lits.iter().map(|l| lit_weight(st, l.0)).max().unwrap_or(0),
            false => 0,
        };
        let w = self.weigher.clause(st, &c.lits, c.goal, c.weight);
        let far = if self.queues.uses(Crit::Far) { self.weigher.far(st, &c.lits) } else { 0 };
        let f = Features {
            id,
            w: w.saturating_add(penalty),
            sym: c.weight.saturating_add(penalty),
            depth: c.depth,
            lits: c.lits.len() as u32,
            plits: c.lits.iter().filter(|l| l.1).count() as u32,
            vars: c.nvars,
            maxlit,
            far,
            goal: c.goal,
        };
        if !self.queues.push(&f) {
            self.stats.unqueued += 1;
        }
    }

    /// With `wait`: the input clauses other than definitions go to the
    /// queues, in the order of their numbers, and wait as derived clauses
    /// do.
    pub(super) fn wait_inputs(&mut self, st: &Store) {
        for c in std::mem::take(&mut self.inputs_left) {
            if self.clauses[c as usize].definition {
                self.inputs_left.push_back(c);
            } else {
                self.enqueue(st, c, 0);
            }
        }
    }

    /// The next given clause: the input clauses left first, then the
    /// queues in turn.
    pub(super) fn pick(&mut self) -> Option<u32> {
        while let Some(c) = self.inputs_left.pop_front() {
            if !self.clauses[c as usize].active {
                return Some(c);
            }
        }
        let clauses = &self.clauses;
        self.queues.pick(|c| !clauses[c as usize].active)
    }
}

#[cfg(test)]
mod tests {
    use super::super::Options;
    use crate::queues::Plan;
    use crate::weights::Weights;

    fn options(settings: &str) -> Option<Options> {
        let mut o = Options::default();
        settings.split(':').all(|s| o.set(s)).then_some(o)
    }

    #[test]
    fn a_plan_replaces_age_and_depth() {
        assert_eq!(options("head").unwrap().plan(), Plan::eres(1, false));
        assert_eq!(options("depth:a7").unwrap().plan(), Plan::eres(7, true));
        let q = options("nosel:q=2depth.w/3w").unwrap();
        assert_eq!(Some(q.plan()), Plan::parse("2depth.w/3w"));
        for mixed in ["a3:q=1w", "q=1w:a3", "depth:q=1w", "q=1w:depth", "q=1x"] {
            assert!(options(mixed).is_none(), "{mixed}");
        }
    }

    #[test]
    fn weights_are_read() {
        let w = options("fw2:vw0:w30:ew3:pm15:ml20").unwrap();
        assert_eq!(w.weights, Weights { fw: 2, vw: 0, ew: 3, pm: 15, ml: 20, ..Weights::default() });
        assert_eq!(w.max_weight, 30);
        let w = options("nwc30:cm15").unwrap();
        assert_eq!(w.weights, Weights { cm: 15, nwc: 30, ..Weights::default() });
        assert!(options("fw").is_none() && options("fx2").is_none());
    }
}
