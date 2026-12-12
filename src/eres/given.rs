//! The choice of the given clause: the queues of the clauses that wait.

use super::Eres;
use crate::queues::Features;

impl Eres {
    /// Put a kept clause in the queues, its weight raised by `penalty`.
    pub(super) fn enqueue(&mut self, id: u32, penalty: u32) {
        let c = &self.clauses[id as usize];
        let f = Features {
            id,
            w: c.weight.saturating_add(penalty),
            depth: c.depth,
            neg: c.lits.iter().all(|l| !l.1),
        };
        self.queues.push(&f);
    }

    /// The next given clause: the input clauses first, then the queues in
    /// turn.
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
