//! The choice of the given fact: the queues of the recipes that wait.

use super::{Recipe, Units};
use crate::queues::Features;

impl Units {
    /// Keep a recipe, of weight `key`, in the queues.
    pub(super) fn enqueue(&mut self, recipe: Recipe, key: u32) {
        let id = self.recipes.len() as u32;
        let neg = match recipe {
            Recipe::Step { rule, res, .. } => !self.rules[rule as usize].lits[res as usize].1,
            Recipe::Fact(f) => !self.facts[f as usize].val,
            Recipe::Rule(r) => self.rules[r as usize].lits.iter().all(|l| !l.1),
        };
        self.recipes.push(recipe);
        self.taken.push(false);
        if !self.queues.push(&Features { id, w: key, depth: 0, neg }) {
            self.stats.unqueued += 1;
        }
    }

    /// The recipe of the next given fact.
    pub(super) fn pick(&mut self) -> Option<u32> {
        let taken = &mut self.taken;
        self.queues.pick(|r| !std::mem::replace(&mut taken[r as usize], true))
    }
}

#[cfg(test)]
mod tests {
    use super::super::Options;
    use crate::queues::Plan;

    fn options(settings: &str) -> Option<Options> {
        let mut o = Options::default();
        settings.split(':').all(|s| o.set(s)).then_some(o)
    }

    #[test]
    fn a_plan_replaces_the_ratio() {
        assert_eq!(options("neg").unwrap().plan(), Plan::unit(4));
        assert_eq!(options("w32:r8").unwrap().plan(), Plan::unit(8));
        assert_eq!(Some(options("neg:q=2w@neg/1age").unwrap().plan()), Plan::parse("2w@neg/1age"));
        for refused in ["r4:q=1w", "q=1w:r4", "q=1depth.w", "q=1x"] {
            assert!(options(refused).is_none(), "{refused}");
        }
    }
}
