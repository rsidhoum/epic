//! The choice of the given clause: the queues of the clauses that wait.

use super::{Clause, Eres, GUESS_COST};
use std::cmp::Reverse;

impl Eres {
    /// Put a kept clause in the queues: by age (or by depth), and by weight
    /// among the all-negative clauses or among the others.
    pub(super) fn enqueue(&mut self, id: u32) {
        let c = &self.clauses[id as usize];
        let w = c.weight + GUESS_COST * c.guesses;
        if self.opts.depth {
            self.shallow.push(Reverse((c.depth, w, id)));
        } else {
            self.fifo.push_back(id);
        }
        if c.lits.iter().all(|l| !l.1) {
            self.neg.push(Reverse((w, id)));
        } else {
            self.other.push(Reverse((w, id)));
        }
    }

    /// The next given clause: the input clauses first, then the queues in
    /// turn.
    pub(super) fn pick(&mut self) -> Option<u32> {
        while let Some(c) = self.inputs_left.pop_front() {
            if !self.clauses[c as usize].active {
                return Some(c);
            }
        }
        for _ in 0..9 {
            let part = self.picks % 9;
            self.picks += 1;
            let c = if part < self.opts.age && self.opts.depth {
                pop_live(&self.clauses, |q| q.pop().map(|r| r.0.2), &mut self.shallow)
            } else if part < self.opts.age {
                pop_live(&self.clauses, |q| q.pop_front(), &mut self.fifo)
            } else if part < self.opts.age + (9 - self.opts.age).div_ceil(2) {
                pop_live(&self.clauses, |q| q.pop().map(|r| r.0.1), &mut self.neg)
            } else {
                pop_live(&self.clauses, |q| q.pop().map(|r| r.0.1), &mut self.other)
            };
            if c.is_some() {
                return c;
            }
        }
        None
    }
}

/// The first entry of a queue whose clause is still waiting.
fn pop_live<Q>(clauses: &[Clause], mut pop: impl FnMut(&mut Q) -> Option<u32>, q: &mut Q) -> Option<u32> {
    while let Some(c) = pop(q) {
        if !clauses[c as usize].active {
            return Some(c);
        }
    }
    None
}
