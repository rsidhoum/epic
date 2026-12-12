//! The choice of the given fact: the queues of the recipes that wait.

use super::equality::atom_weight;
use super::{REFLEXIVITY, Recipe, SWAPPED, Units};
use crate::problem::Using;
use crate::queues::{Crit, Features};
use crate::store::Store;
use crate::translate::Lifted;
use crate::under::vars_of;
use std::time::Instant;

impl Units {
    /// Keep a recipe, of weight `key`, in the queues. The variables of a
    /// step are those that `canon_under` has just counted in `hvars`, when
    /// `leaf` weighed its result.
    pub(super) fn enqueue(&mut self, st: &Store, recipe: Recipe, key: u32) {
        let id = self.recipes.len() as u32;
        let mut f = Features { id, w: key, sym: key, lits: 1, maxlit: key, ..Features::default() };
        match recipe {
            Recipe::Step { rule, res, start, .. } => {
                let n = self.rules[rule as usize].lits.len() - 1;
                let facts = &self.rprem[start as usize..start as usize + n];
                let goal = self.supported(rule, facts.iter().copied());
                let depth = self.depth(rule, facts.iter().copied());
                let level = self.level(rule, facts.iter().copied());
                f = Features { id, level, ..self.step_features(st, rule, res, key, goal, depth) };
            }
            Recipe::Fact(g) => {
                let x = &self.facts[g as usize];
                let l = [(x.atom, x.val)];
                f.w = self.weigher.clause(st, &l, x.goal, key);
                if self.queues.uses(Crit::Far) {
                    f.far = self.weigher.far(st, &l);
                }
                (f.plits, f.vars, f.depth, f.goal, f.level) =
                    (x.val as u32, x.nvars, x.depth, x.goal, x.level);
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
                (f.goal, f.level) = (x.goal, x.level);
            }
        }
        self.recipes.push(recipe);
        self.taken.push(false);
        if !self.queues.push(&f) {
            self.stats.unqueued += 1;
        }
    }

    /// What the queues know of the result of a step of rule `r` on its
    /// literal `res`, of weight `key`, descending from the goal or not, at
    /// `depth`, but its number. The unifier of the step is in place, and
    /// `hvars` holds its variables.
    fn step_features(&mut self, st: &Store, r: u32, res: u32, key: u32, goal: bool, depth: u32) -> Features {
        let l = self.rules[r as usize].lits[res as usize];
        let w = self.weigher.lit_under(st, &self.u, l, 0, goal, key);
        let far = if self.queues.uses(Crit::Far) { self.weigher.far_under(st, &self.u, l, 0) } else { 0 };
        let (plits, vars) = (l.1 as u32, self.hvars.len() as u32);
        Features { w, sym: key, depth, lits: 1, plits, vars, maxlit: key, far, goal, ..Features::default() }
    }

    /// With `lrs`: is the result of a step of rule `r` on literal `res`, of
    /// weight `key`, with the facts `facts`, beyond the limits of the
    /// queues? As `step_features`, the unifier of the step is in place.
    pub(super) fn beyond(
        &mut self,
        st: &Store,
        r: u32,
        res: u32,
        key: u32,
        facts: impl Iterator<Item = u32> + Clone,
    ) -> bool {
        let goal = self.supported(r, facts.clone());
        let (depth, level) = (self.depth(r, facts.clone()), self.level(r, facts));
        let f = self.step_features(st, r, res, key, goal, depth);
        self.queues.beyond(&Features { id: self.recipes.len() as u32, level, ..f })
    }

    /// With `lrs`, when an update is due: set the limits of the queues to
    /// what the search can still give.
    fn maintain(&mut self) {
        let Some(lrs) = &mut self.lrs else { return };
        let Some(n) = lrs.plan(self.stats.given, self.stats.generated, self.queues.limited()) else { return };
        let t0 = Instant::now();
        let taken = &self.taken;
        self.queues.limit(n, |r| !taken[r as usize]);
        lrs.charge(t0.elapsed());
    }

    /// Does a step of rule `r` with the facts `facts` use the goal: does
    /// the rule or one of the facts descend from it?
    pub(super) fn supported(&self, r: u32, mut facts: impl Iterator<Item = u32>) -> bool {
        let goal = |f: u32| f != REFLEXIVITY && self.facts[(f & !SWAPPED) as usize].goal;
        self.rules[r as usize].goal || facts.any(goal)
    }

    /// The depth of what rule `r` and the facts `facts` make: one more than
    /// the deepest of those facts, of the equations that rewrote `r`, and
    /// with `lvage` of `r` itself.
    fn depth(&self, r: u32, facts: impl Iterator<Item = u32>) -> u32 {
        let eqs = self.rules[r as usize].eqs.iter().map(|e| e.0);
        let facts = facts.filter(|&f| f != REFLEXIVITY).map(|f| f & !SWAPPED);
        1 + facts.chain(eqs).map(|f| self.facts[f as usize].depth).max().unwrap_or(0).max(self.rule_age(r))
    }

    /// The depth of rule `r` as a premise: with `lvage` its level, else 0
    /// (only facts count).
    pub(super) fn rule_age(&self, r: u32) -> u32 {
        if self.opts.lvage { self.rules[r as usize].level } else { 0 }
    }

    /// The level of what rule `r` and the facts `facts` make: the least of
    /// theirs.
    fn level(&self, r: u32, facts: impl Iterator<Item = u32>) -> u32 {
        let facts = facts.filter(|&f| f != REFLEXIVITY).map(|f| self.facts[(f & !SWAPPED) as usize].level);
        facts.fold(self.rules[r as usize].level, u32::min)
    }

    /// With `deepen`, once the search has run out of facts: the search
    /// again from the input (`lifted`, `using`, as `Units::new` takes
    /// them), with every limit that dropped facts doubled (`max_weight`
    /// and `max_vars` both, as `heavy` counts the two). None if no limit
    /// dropped any, or if none can grow.
    pub fn deeper(&self, st: &mut Store, lifted: &[Lifted], using: &Using) -> Option<Units> {
        let (s, mut o) = (&self.stats, self.opts);
        let twice = |n: u32| n.saturating_mul(2);
        if s.heavy > 0 {
            (o.max_weight, o.max_vars) = (twice(o.max_weight), twice(o.max_vars));
        }
        if o.act != 0 && s.given >= o.act as usize {
            o.act = twice(o.act);
        }
        if s.limited > 0 {
            o.lrs = twice(o.lrs);
        }
        if o == self.opts {
            return None;
        }
        let mut next = Units::new(st, lifted, self.bot, o, using);
        next.stats.deepened = s.deepened + 1;
        Some(next)
    }

    /// The recipe of the next given fact; none once `act` facts have
    /// been given.
    pub(super) fn pick(&mut self) -> Option<u32> {
        if self.opts.act != 0 && self.stats.given >= self.opts.act as usize {
            return None;
        }
        self.maintain();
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
        assert_eq!((options("neg").unwrap().lrs, options("lrs").unwrap().lrs), (0, 10));
        assert_eq!(options("act30:lrs15").unwrap().lrs, 15);
        assert!(options("lrs0").is_none());
        assert!(!options("neg").unwrap().deepen && options("w32:deepen").unwrap().deepen);
    }

    #[test]
    fn levels_are_read() {
        assert!(!options("neg").unwrap().lvage && options("neg:lvage").unwrap().lvage);
        assert!(options("q=1level.w/4w@-lv2").is_some());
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
        for refused in ["r4:q=1w", "q=1w:r4", "q=1x", "q=1hint.w", "q=1w@-hint", "q=1core.w"] {
            assert!(options(refused).is_none(), "{refused}");
        }
    }
}
