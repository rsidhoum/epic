//! The choice of the given clause: the queues of the clauses that wait.

use super::{Eres, GUESS_COST, Origin, Sos, Task, clause_weight, lit_weight};
use crate::clausify::Lit;
use crate::problem::Using;
use crate::queues::{Crit, Features, Queues};
use crate::store::{Store, TermId};
use crate::subsume::clause_mask;
use crate::translate::Lifted;
use crate::weights::Weigher;
use std::time::Instant;

impl Eres {
    /// Put a kept clause in the queues, its weight raised by `penalty`.
    pub(super) fn enqueue(&mut self, st: &Store, id: u32, penalty: u32) {
        let core = self.in_core(&self.clauses[id as usize].deps);
        self.stats.core_kept += core as usize;
        let c = &self.clauses[id as usize];
        let f = features(&mut self.weigher, &self.queues, st, &c.lits, c.weight, c.goal, penalty);
        let hint = !self.hints.is_empty() && self.hints.aims(st, &c.lits, c.nvars, c.weight, c.mask, &c.fv);
        self.stats.hinted += hint as usize;
        let f = Features { id, depth: c.depth, vars: c.nvars, hint, level: c.level, core, ..f };
        if !self.queues.push(&f) {
            self.stats.unqueued += 1;
        }
    }

    /// With `lrs`: is the clause that `derive` is about to keep, with
    /// literals `lits` over `n` variables and premises `pv`, beyond the
    /// limits of the queues?
    pub(super) fn beyond(&mut self, st: &Store, lits: &[Lit], n: u32, pv: &[(u32, Box<[TermId]>)]) -> bool {
        let premises = || pv.iter().map(|p| &self.clauses[p.0 as usize]);
        let guesses = premises().map(|c| c.guesses).max().unwrap_or(0) + self.guess as u32;
        let depth = premises().map(|c| c.depth).max().unwrap_or(0) + 1;
        let goal = premises().any(|c| c.goal);
        let level = premises().map(|c| c.level).min().unwrap_or(0);
        let (weight, penalty) = (clause_weight(st, lits), GUESS_COST * guesses);
        let f = features(&mut self.weigher, &self.queues, st, lits, weight, goal, penalty);
        let hint = !self.hints.is_empty() && {
            let (mask, fv) = (clause_mask(st, lits), crate::subsume::features(st, lits));
            self.hints.aims(st, lits, n, weight, mask, &fv)
        };
        let id = self.clauses.len() as u32;
        let core = self.in_core(&self.deps_of(pv));
        self.queues.beyond(&Features { id, depth, vars: n, hint, level, core, ..f })
    }

    /// With `lrs`, when an update is due: set the limits of the queues to
    /// what the search can still give.
    fn maintain(&mut self) {
        let Some(lrs) = &mut self.lrs else { return };
        let Some(n) = lrs.plan(self.stats.given, self.stats.generated, self.queues.limited()) else { return };
        let t0 = Instant::now();
        let clauses = &self.clauses;
        self.queues.limit(n, |c| !clauses[c as usize].active);
        lrs.charge(t0.elapsed());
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

    /// With `keepN`, when more than N clauses wait: delete the derived ones
    /// that the next N/2 picks would not take. Not again before N/2 more
    /// clauses wait, should input clauses that wait be more than N. A
    /// waiting clause that is not made is named by no other (premises,
    /// indexes and tasks name active clauses, or made ones; `kept_units`
    /// skips deleted clauses), so its literals and premises are freed; but
    /// a made clause may be a premise, and stays: one made before the
    /// search (`prep`, `gs`), or a unit made to delete literals (`kdel`).
    fn drop_worst(&mut self) {
        let keep = self.opts.keep as usize;
        let (held, grown) = self.queues.held();
        if keep == 0 || held <= keep || grown < (keep / 2).max(1) {
            return;
        }
        let clauses = &mut self.clauses;
        let (_, reached) = self.queues.reach(keep / 2, |c| !clauses[c as usize].active);
        let pruned = &mut self.stats.pruned;
        self.queues.retain(|c| {
            let x = &mut clauses[c as usize];
            if x.active {
                return false;
            }
            if matches!(x.origin, Origin::Input) || x.just.is_some() || reached.contains(&c) {
                return true;
            }
            (x.dead, x.active) = (true, true);
            (x.lits, x.sel) = (Box::new([]), Box::new([]));
            x.origin = Origin::Derived { prem: Box::new([]) };
            *pruned += 1;
            false
        });
    }

    /// With `deepen`, once the search has run out of clauses: the search
    /// again from the input (`lifted`, `using`, `end`, as `Eres::new`
    /// takes them), with every limit that dropped clauses doubled. None if
    /// no limit dropped any, or if none can grow.
    pub fn deeper(
        &self,
        st: &mut Store,
        lifted: &[Lifted],
        using: &Using,
        end: Option<Instant>,
    ) -> Option<Eres> {
        let (s, mut o) = (&self.stats, self.opts);
        let twice = |n: u32| n.saturating_mul(2);
        if s.heavy > 0 {
            o.max_weight = twice(o.max_weight);
        }
        if o.act != 0 && s.given >= o.act as usize {
            o.act = twice(o.act);
        }
        if s.limited > 0 {
            o.lrs = twice(o.lrs);
        }
        if s.pruned > 0 {
            o.keep = twice(o.keep);
        }
        if o == self.opts {
            return None;
        }
        let mut next = Eres::new(st, lifted, self.bot, o, using, end);
        next.stats.deepened = s.deepened + 1;
        Some(next)
    }

    /// With `sos`, before the first pick: the input clauses outside the
    /// support are given first (after the definitions): their inferences
    /// with each other are dropped anyway; with `sost` they infer on all
    /// their literals. Without a goal clause nothing is given, since the
    /// search would be plain `eres`.
    pub(super) fn support(&mut self) {
        if !self.clauses.iter().any(|c| c.goal && !c.dead) {
            self.stats.unsupported += self.inputs_left.len();
            self.inputs_left.clear();
            return;
        }
        let clauses = &self.clauses;
        let key = |&c: &u32| (!clauses[c as usize].definition, clauses[c as usize].goal);
        self.inputs_left.make_contiguous().sort_by_key(key);
        if self.opts.sos == Sos::Total {
            for c in self.clauses.iter_mut().filter(|c| !c.goal && !c.definition) {
                c.sel = (0..c.lits.len() as u32).collect();
            }
        }
    }

    /// With `sos`, after a clause outside the support is given: of its
    /// inferences (all those queued, since the list was empty when it was
    /// picked), keep those with a partner in the support or a definition.
    /// Simplifications are not restricted.
    pub(super) fn keep_supported(&mut self) {
        let (c, before) = (&self.clauses, self.tasks.len());
        let goal = |x: u32| c[x as usize].goal;
        self.tasks.retain(|&t| match t {
            Task::Resolve(a, _, b, _) | Task::Superpose(a, _, _, b, _, _) => {
                goal(a) || goal(b) || c[a as usize].definition || c[b as usize].definition
            }
            Task::Factor(x, ..) | Task::Reflect(x, _) | Task::EqFactor(x, ..) => goal(x),
        });
        self.stats.unsupported += before - self.tasks.len();
    }

    /// The next given clause: the input clauses left first, then the
    /// queues in turn; none once `act` clauses have been given.
    pub(super) fn pick(&mut self) -> Option<u32> {
        while let Some(c) = self.inputs_left.pop_front() {
            if !self.clauses[c as usize].active {
                return Some(c);
            }
        }
        if self.opts.act != 0 && self.stats.given >= self.opts.act as usize {
            return None;
        }
        self.maintain();
        self.drop_worst();
        let clauses = &self.clauses;
        self.queues.pick(|c| !clauses[c as usize].active)
    }
}

/// What the queues know of a clause with literals `lits`, of `weight`
/// symbols, but its number, depth and variables.
fn features(
    weigher: &mut Weigher,
    queues: &Queues,
    st: &Store,
    lits: &[Lit],
    weight: u32,
    goal: bool,
    penalty: u32,
) -> Features {
    let maxlit = match queues.uses(Crit::MaxLit) {
        true => lits.iter().map(|l| lit_weight(st, l.0)).max().unwrap_or(0),
        false => 0,
    };
    let w = weigher.clause(st, lits, goal, weight);
    let far = if queues.uses(Crit::Far) { weigher.far(st, lits) } else { 0 };
    Features {
        w: w.saturating_add(penalty),
        sym: weight.saturating_add(penalty),
        lits: lits.len() as u32,
        plits: lits.iter().filter(|l| l.1).count() as u32,
        maxlit,
        far,
        goal,
        ..Features::default()
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Options, Sos};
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

    #[test]
    fn the_seed_goes_to_the_plan() {
        let p = options("q=1age/4rnd:seed7:rq").unwrap().plan();
        assert_eq!((p.seed, p.random), (7, true));
        let p = options("seed3:a2").unwrap().plan();
        assert_eq!(p, Plan { seed: 3, ..Plan::eres(2, false) });
        assert!(options("seed").is_none());
    }

    #[test]
    fn limits_are_read() {
        assert_eq!(options("nosel").unwrap().act, 0);
        assert_eq!(options("act30:nosel").unwrap().act, 30);
        assert!(options("act").is_none());
        assert_eq!((options("nosel").unwrap().lrs, options("lrs").unwrap().lrs), (0, 10));
        assert_eq!(options("act30:lrs5").unwrap().lrs, 5);
        assert!(options("lrs0").is_none());
        assert_eq!(options("keep500000").unwrap().keep, 500000);
        assert!(options("keep0").is_none());
        assert!(!options("nosel").unwrap().deepen && options("w20:deepen").unwrap().deepen);
    }

    #[test]
    fn levels_are_read() {
        assert!(!options("nosel").unwrap().lvage && options("lvage:wait").unwrap().lvage);
        assert!(options("q=1level.w/4w@lv0:lvage").is_some() && options("q=1w@lv").is_none());
    }

    #[test]
    fn support_is_read() {
        assert_eq!(options("nosel").unwrap().sos, Sos::Off);
        assert_eq!(options("sos:nosel").unwrap().sos, Sos::On);
        assert_eq!(options("sost").unwrap().sos, Sos::Total);
    }

    #[test]
    fn elimination_is_read() {
        assert_eq!(options("nosel").unwrap().pe, None);
        assert_eq!(options("pe").unwrap().pe, Some(0));
        assert_eq!(options("pe3:nosel").unwrap().pe, Some(3));
    }

    #[test]
    fn preprocessing_is_read() {
        assert!(!options("nosel").unwrap().prep);
        assert!(options("pe:prep").unwrap().prep);
        assert!(options("prep2").is_none());
    }

    #[test]
    fn unit_resulting_is_read() {
        assert!(!options("nosel").unwrap().urr);
        assert!(options("sos:urr").unwrap().urr);
    }

    #[test]
    fn literal_rewriting_is_read() {
        assert!(!options("urr").unwrap().flr);
        assert!(options("flr:urr").unwrap().flr);
    }

    #[test]
    fn resolution_can_be_off() {
        assert!(!options("urr").unwrap().nores);
        assert!(options("urr:nores").unwrap().nores);
    }
}
