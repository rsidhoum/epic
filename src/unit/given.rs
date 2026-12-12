//! The choice of the given fact: the queues of the recipes that wait.

use super::equality::atom_weight;
use super::{REFLEXIVITY, Recipe, SWAPPED, Units};
use crate::queues::{Crit, Features};
use crate::store::Store;
use crate::under::vars_of;

impl Units {
    /// Keep a recipe, of weight `key`, in the queues. The variables of a
    /// step are those that `canon_under` has just counted in `hvars`, when
    /// `leaf` weighed its result.
    pub(super) fn enqueue(&mut self, st: &Store, recipe: Recipe, key: u32) {
        let id = self.recipes.len() as u32;
        let mut f = Features { id, w: key, sym: key, lits: 1, maxlit: key, ..Features::default() };
        match recipe {
            Recipe::Step { rule, res, start, .. } => {
                let x = &self.rules[rule as usize];
                let facts = &self.rprem[start as usize..start as usize + x.lits.len() - 1];
                let l = x.lits[res as usize];
                f.goal = self.supported(rule, facts.iter().copied());
                f.w = self.weigher.lit_under(st, &self.u, l, 0, f.goal, key);
                if self.queues.uses(Crit::Far) {
                    f.far = self.weigher.far_under(st, &self.u, l, 0);
                }
                f.plits = l.1 as u32;
                f.vars = self.hvars.len() as u32;
                f.depth = self.depth(rule, facts.iter().copied());
            }
            Recipe::Fact(g) => {
                let x = &self.facts[g as usize];
                let l = [(x.atom, x.val)];
                f.w = self.weigher.clause(st, &l, x.goal, key);
                if self.queues.uses(Crit::Far) {
                    f.far = self.weigher.far(st, &l);
                }
                (f.plits, f.vars, f.depth, f.goal) = (x.val as u32, x.nvars, x.depth, x.goal);
            }
            Recipe::Rule(r) => {
                let x = &self.rules[r as usize];
                let mut vars = Vec::new();
                for &(a, _) in x.lits.iter() {
                    st.atoms[a as usize].args.iter().for_each(|&t| vars_of(st, t, &mut vars));
                }
                f.w = self.weigher.clause(st, &x.lits, x.goal, key);
                if self.queues.uses(Crit::Far) {
                    f.far = self.weigher.far(st, &x.lits);
                }
                f.lits = x.lits.len() as u32;
                f.plits = x.lits.iter().filter(|l| l.1).count() as u32;
                f.vars = vars.len() as u32;
                f.maxlit = x.lits.iter().map(|l| atom_weight(st, l.0)).max().unwrap_or(0);
                f.depth = self.depth(r, std::iter::empty());
                f.goal = x.goal;
            }
        }
        self.recipes.push(recipe);
        self.taken.push(false);
        if !self.queues.push(&f) {
            self.stats.unqueued += 1;
        }
    }

    /// Does a step of rule `r` with the facts `facts` use the goal: does
    /// the rule or one of the facts descend from it?
    pub(super) fn supported(&self, r: u32, mut facts: impl Iterator<Item = u32>) -> bool {
        let goal = |f: u32| f != REFLEXIVITY && self.facts[(f & !SWAPPED) as usize].goal;
        self.rules[r as usize].goal || facts.any(goal)
    }

    /// The depth of what rule `r` and the facts `facts` make: one more than
    /// the deepest of those facts and of the equations that rewrote `r`.
    fn depth(&self, r: u32, facts: impl Iterator<Item = u32>) -> u32 {
        let eqs = self.rules[r as usize].eqs.iter().map(|e| e.0);
        let facts = facts.filter(|&f| f != REFLEXIVITY).map(|f| f & !SWAPPED);
        1 + facts.chain(eqs).map(|f| self.facts[f as usize].depth).max().unwrap_or(0)
    }

    /// The recipe of the next given fact; none once `act` facts have
    /// been given.
    pub(super) fn pick(&mut self) -> Option<u32> {
        if self.opts.act != 0 && self.stats.given >= self.opts.act as usize {
            return None;
        }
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
    fn limits_are_read() {
        assert_eq!(options("neg").unwrap().act, 0);
        assert_eq!(options("neg:act30").unwrap().act, 30);
        assert!(options("act").is_none());
    }

    #[test]
    fn support_is_read() {
        assert!(!options("neg").unwrap().sos);
        assert!(options("neg:sos").unwrap().sos);
    }

    #[test]
    fn the_seed_goes_to_the_plan() {
        let p = options("seed3:rq:q=1rnd/3w").unwrap().plan();
        assert_eq!((p.seed, p.random), (3, true));
        assert_eq!(options("r8:seed5").unwrap().plan(), Plan { seed: 5, ..Plan::unit(8) });
    }

    #[test]
    fn a_plan_replaces_the_ratio() {
        assert_eq!(options("neg").unwrap().plan(), Plan::unit(4));
        assert_eq!(options("w32:r8").unwrap().plan(), Plan::unit(8));
        assert_eq!(Some(options("neg:q=2w@neg/1age").unwrap().plan()), Plan::parse("2w@neg/1age"));
        assert!(options("q=1depth.w").is_some());
        for refused in ["r4:q=1w", "q=1w:r4", "q=1x"] {
            assert!(options(refused).is_none(), "{refused}");
        }
    }
}
