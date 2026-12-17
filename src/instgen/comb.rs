//! `fifo:resN` and `cost:resN`: `eres` in turn with instance generation,
//! on its SAT problem, as iProver combines instantiation and resolution
//! (`--comb_mode`, with `--res_to_prop_solver active`).
//!
//! The two searches share one `Refutation`. The `eres` search has its
//! default settings and `satcheckN`: a turn of it ends after N given
//! clauses, when it hands over the pairs that give those clauses with
//! their variables at `bot` (`Status::Check`), or with a refutation, or
//! when it runs out of clauses. A turn goes on across the steps until
//! then, so the search does not depend on the speed of the machine.
//! Between two turns, instance generation makes one round, whose SAT call
//! sees the pairs of both searches; once it has stopped, it makes a round
//! again only after a turn that adds to the SAT problem. Every pair is a
//! critical formula, which the SAT problem builds itself from its epsilon
//! term and its witness: the proof is checked whole, whichever search
//! found its pairs, and without a core (`--no-proof`) it certifies the
//! pairs of both.
//!
//! The pairs of `eres` only constrain the models: instance generation does
//! not take their terms as its own, as in iProver the clauses of
//! resolution go to the solver and not to instantiation. When it took
//! them, the epsilon terms of the clauses of `eres` got schemas once the
//! conflicts ran out, and on `examples/epr-sat.p`, where each search alone
//! gives up, instance generation then ran on with thousands of them. A
//! pair that instance generation comes to make after `eres` is its own
//! from then on (`InstGen::adopt`), so that its search is the one it
//! would make alone in the same models.

use super::InstGen;
use crate::clausify::Lit;
use crate::eres::Eres;
use crate::model::Checked;
use crate::refutation::{Pair, Refutation};
use crate::strategy::{Outcome, SLICE, Saturate, Search, Status, Step};
use std::time::Duration;

#[derive(Default, Debug, Clone, Copy, PartialEq, Eq)]
struct Stats {
    /// Turns of `eres` that ended.
    turns: usize,
    /// Its pairs new to the SAT problem, and its equality lemmas.
    adopted: usize,
    /// Those pairs that instance generation then made too.
    taken: usize,
    /// Its refutations.
    refuted: usize,
}

/// The search of `fifo:resN` and `cost:resN`.
pub struct Comb<'a> {
    ig: InstGen<'a>,
    eres: Eres,
    /// The time that `eres` runs in one step.
    slice: Duration,
    /// `eres` has run out of clauses.
    saturated: bool,
    /// A turn of `eres` is under way: the next step goes on with it.
    turn: bool,
    /// Instance generation has stopped: it makes no round until a turn
    /// adds to the SAT problem.
    stopped: bool,
    /// Why it stopped, for `--verbose`.
    why: &'static str,
    /// The last turn ended with a refutation: the SAT call of the next
    /// round is to find it.
    refuted: bool,
    stats: Stats,
}

impl<'a> Comb<'a> {
    /// `eres` is made on the store of `ig`, with its `bot`.
    pub fn new(ig: InstGen<'a>, eres: Eres) -> Self {
        Comb {
            ig,
            eres,
            slice: SLICE,
            saturated: false,
            turn: false,
            stopped: false,
            why: "",
            refuted: false,
            stats: Stats::default(),
        }
    }

    fn stats(&self) -> Stats {
        Stats { taken: self.ig.taken, ..self.stats }
    }
}

impl<'a> Search<'a> for Comb<'a> {
    fn step(&mut self) -> Step {
        if self.ig.r.config.expired() {
            return Step::Done(Outcome::Timeout);
        }
        if !self.turn && !self.stopped {
            match self.ig.round() {
                Step::Continue => {}
                Step::Stopped(why) if !self.saturated => (self.stopped, self.why) = (true, why),
                other => return other,
            }
            if std::mem::take(&mut self.refuted) {
                eprintln!("% the critical formulas of a refutation are satisfiable (a bug)");
            }
        }
        if self.saturated {
            return Step::Continue;
        }
        self.turn = true;
        let r = &mut self.ig.r;
        let (pairs, lemmas) = match self.eres.saturate(r.st, r.config.until(self.slice)) {
            Status::Running => return Step::Continue,
            Status::Check(pairs, _) => (pairs, Vec::new()),
            Status::Refuted(pairs, lemmas) => {
                self.stats.refuted += 1;
                // the next round solves, whatever these add
                (self.refuted, self.stopped) = (true, false);
                (pairs, lemmas)
            }
            Status::Saturated => {
                (self.saturated, self.turn) = (true, false);
                return if self.stopped { Step::Stopped(self.why) } else { Step::Continue };
            }
        };
        self.turn = false;
        self.stats.turns += 1;
        let new = self.ig.adopt(pairs, lemmas);
        self.stats.adopted += new;
        if new > 0 {
            self.stopped = false;
        }
        Step::Continue
    }

    fn refutation(&mut self) -> &mut Refutation<'a> {
        &mut self.ig.r
    }

    fn model(&mut self) -> Option<Checked> {
        self.ig.model()
    }

    fn statistics(&self) -> String {
        format!("{} eres {} comb {:?}", self.ig.statistics(), self.eres.statistics(), self.stats())
    }

    fn hints(&self) -> Vec<Vec<Lit>> {
        self.eres.hints(self.ig.r.st)
    }
}

impl InstGen<'_> {
    /// Add the critical formulas and the equality lemmas of `eres` to the
    /// SAT problem; how many were new to it. The new formulas and the
    /// atoms that come with them are marked as not of this search, which
    /// registers their terms only if it makes them itself
    /// (`add_critical`).
    fn adopt(&mut self, pairs: Vec<Pair>, lemmas: Vec<Vec<Lit>>) -> usize {
        let before = self.r.instances() + self.r.lemmas();
        for p in pairs {
            if !self.r.contains(p) {
                let atoms = self.r.add(p);
                self.foreign_atoms.extend(atoms);
                if let Some(f) = self.r.last_form() {
                    self.foreign.insert(p, f);
                }
            }
        }
        for l in lemmas {
            self.r.add_lemma(l);
        }
        self.r.instances() + self.r.lemmas() - before
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Criteria, Grounding, Options, Settings};
    use super::*;
    use crate::eres;
    use crate::problem::{self, Problem};
    use crate::refutation::Config;
    use crate::sine::Selection;
    use crate::store::Store;
    use std::path::Path;

    /// `fifo:res10` on `examples/res.p`, with `slice` for `eres` in a
    /// step: the steps, the rounds, the critical formulas of the SAT
    /// problem and the figures of the turns, once it is refuted.
    fn search(slice: Duration) -> (usize, usize, usize, Stats) {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/res.p");
        let (statements, sorts) = problem::load(&file, None, false).ok().unwrap();
        let mut st = Store::new();
        let problem = Problem::new("res".into(), statements, sorts, &mut st).ok().unwrap();
        let config = Config { deadline: None, certify: true, minimize: false, trace: false, cax: false };
        let r = Refutation::new(&mut st, &problem, &config);
        let lifted = problem.lift(r.st).unwrap();
        let using = problem.using(r.st, false, false, false, Selection::default());
        let o = eres::Options { satcheck: 10, ..Default::default() };
        let eres = Eres::new(r.st, &lifted, r.bot, o, &using, None);
        let options = Options {
            batch: 2048,
            grounding: Grounding::First,
            max_weight: 400,
            age_ratio: 1,
            cheapest_first: false,
            dismatching: false,
            activity: 0,
            selection: Criteria::default(),
            plan: None,
            learn: 0,
            learn_factor: 2,
            soft: false,
            subsumption: false,
            model: false,
            nofacts: false,
            sorts: false,
        };
        let mut comb = Comb::new(InstGen::new(r, options, using, &problem, false), eres);
        comb.slice = slice;
        let mut steps = 1;
        let end = loop {
            match comb.step() {
                Step::Continue => steps += 1,
                end => break end,
            }
        };
        assert_eq!(end, Step::Done(Outcome::Proved));
        assert!(comb.ig.r.proof().checked.is_some());
        (steps, comb.ig.r.stats.rounds, comb.ig.r.instances(), comb.stats())
    }

    /// A turn of `eres` ends after its N given clauses, however many
    /// steps that takes: with no time in a step, `eres` gives way after a
    /// few inferences, and the search is the same in more steps. On this
    /// problem the SAT call refutes the pairs of both searches before
    /// `eres` has a refutation, and instance generation comes to make
    /// pairs that `eres` added before.
    #[test]
    fn the_search_is_the_same_at_any_speed() {
        let (fast, slow) = (search(SLICE), search(Duration::ZERO));
        assert!(slow.0 > fast.0, "{} steps, then {}", fast.0, slow.0);
        assert_eq!((fast.1, fast.2, fast.3), (slow.1, slow.2, slow.3));
        let stats = fast.3;
        assert!(stats.turns == 3 && stats.adopted > 0 && stats.taken > 0 && stats.refuted == 0, "{stats:?}");
    }

    /// `resN` needs its number, and does not go with `gt=`, in either
    /// order: `eres` grounds at the first constant.
    #[test]
    fn turns_are_read() {
        let mut s = Settings::default();
        assert!(s.set("res5") && s.res == 5);
        assert!(s.set("gt=first") && !s.set("gt=min") && s.grounding == Grounding::First);
        let mut s = Settings::default();
        assert!(s.set("gt=cmax") && !s.set("res5") && s.res == 0);
        for bad in ["res", "res0", "res-1", "resx"] {
            assert!(!Settings::default().set(bad), "{bad}");
        }
    }
}
