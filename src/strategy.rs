//! The strategies: their names and settings on the command line, and what
//! they have in common.

use crate::clausify::Lit;
use crate::eres::{self, Eres};
use crate::hol::Lambda;
use crate::instgen::{self, InstGen};
use crate::problem::{Problem, Using};
use crate::refutation::{Config, Pair, Refutation, Stats};
use crate::sine;
use crate::store::Store;
use crate::unit::{self, Units};
use std::fmt;
use std::time::{Duration, Instant};

/// The time that `unit` and `eres` run before they give way.
const SLICE: Duration = Duration::from_millis(20);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Proved,
    /// Every strategy stopped without an answer.
    GaveUp,
    Timeout,
}

/// The result of one step of a search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step {
    Continue,
    Done(Outcome),
    /// This search can do nothing more, which proves nothing.
    Stopped,
}

/// A running search for a refutation.
pub trait Search<'a> {
    fn step(&mut self) -> Step;
    fn refutation(&mut self) -> &mut Refutation<'a>;
    /// Statistics, for `--verbose`.
    fn statistics(&self) -> String;
    /// Once it has a refutation: the clauses it derived for it that a later
    /// run may take as hints (`--save-hints`).
    fn hints(&self) -> Vec<Vec<Lit>> {
        Vec::new()
    }
}

/// The strategies run side by side by default. Each `unit` setting proves
/// condensed-detachment problems that the others miss.
pub const DEFAULT: [&str; 8] =
    ["fifo", "cost", "eres", "eres:nosel", "unit:w32:r8", "unit:neg", "unit:r16", "unit:v5"];

/// Those for problems with equality. Equality is native in most of them;
/// with its axioms, `cost` and `unit:neg` prove in a fraction of a second
/// problems that take the others more than ten seconds. On problems with
/// equality, `unit:w32:r8`, `unit:v5` and `unit:neg` add little to
/// `unit:r16`; `eres:head:depth:a7` proves Horn problems whose rules must
/// compose, as the Principia theorems of LCL.
pub const EQUALITY: [&str; 8] = [
    "fifo",
    "cost",
    "eres",
    "eres:nosel",
    "eres:head:depth:a7",
    "unit:r16",
    "cost:axioms",
    "unit:neg:axioms",
];

/// Those for higher-order problems.
pub const HIGHER_ORDER: [&str; 8] = [
    "cost",
    "fifo:lam",
    "fifo:noext",
    "eres",
    "eres:lam:pattern",
    "eres:lam:noext",
    "unit:w32:r8",
    "unit:neg",
];

/// A strategy with its settings, written as `unit:neg:w48:r8`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Strategy {
    name: String,
    kind: Kind,
    /// Try the lambda templates of a higher-order problem (`lam`).
    lambdas: bool,
    /// Leave its extensionality axioms out (`noext`).
    noext: bool,
    /// Leave out the axioms that the selection does not take (`sine`,
    /// `sine15`, `sd2`, `sg5`); without a conjecture, guess the goal
    /// (`gtg`, `gtgp2`, `gtgs3`); leave out the unused definitions
    /// (`updr`).
    selection: sine::Selection,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    InstGen(instgen::Settings),
    Unit(unit::Options),
    Eres(eres::Options),
}

/// A setting of a strategy string as its name and its number: `w48` is
/// (`w`, 48) and `nosel` is (`nosel`, no number). The number starts at the
/// first digit.
pub fn setting(s: &str) -> (&str, Option<u32>) {
    match s.find(|c: char| c.is_ascii_digit()) {
        Some(i) => match s[i..].parse() {
            Ok(n) => (&s[..i], Some(n)),
            Err(_) => (s, None),
        },
        None => (s, None),
    }
}

impl Strategy {
    pub fn parse(name: &str) -> Option<Self> {
        let (base, settings) = name.split_once(':').map_or((name, None), |(b, s)| (b, Some(s)));
        let mut kind = match base {
            "fifo" => Kind::InstGen(instgen::Settings::default()),
            "cost" => Kind::InstGen(instgen::Settings { cheapest_first: true, ..Default::default() }),
            "unit" => Kind::Unit(unit::Options::default()),
            "eres" => Kind::Eres(eres::Options::default()),
            _ => return None,
        };
        let (mut lambdas, mut noext) = (false, false);
        let mut selection = sine::Selection::default();
        // each search reads its own settings
        for s in settings.into_iter().flat_map(|s| s.split(':')) {
            let known = match s {
                "lam" => {
                    lambdas = true;
                    true
                }
                "noext" => {
                    noext = true;
                    true
                }
                _ if selection.set(s) => true,
                _ => match &mut kind {
                    Kind::InstGen(o) => o.set(s),
                    Kind::Unit(o) => o.set(s),
                    Kind::Eres(o) => o.set(s),
                },
            };
            if !known {
                return None;
            }
        }
        Some(Strategy { name: name.to_string(), kind, lambdas, noext, selection })
    }

    /// The figures of `--verbose` on the inputs a search uses.
    fn count(&self, problem: &Problem, using: &Using, stats: &mut Stats) {
        stats.kept = using.kept();
        stats.levels = using.levels();
        stats.goals = problem.goals(self.selection.guess).into_iter().filter(|&g| g).count();
    }

    /// Start the strategy; `None` if it does not apply to the problem.
    pub fn start<'a>(
        &self,
        st: &'a mut Store,
        problem: &'a Problem,
        config: &'a Config,
        options: instgen::Options,
    ) -> Option<Box<dyn Search<'a> + 'a>> {
        match self.kind {
            Kind::InstGen(s) => {
                let mut r = Refutation::new(st, problem, config);
                let using = problem.using(r.st, s.axioms, self.lambdas, self.noext, self.selection);
                self.count(problem, &using, &mut r.stats);
                let options = instgen::Options {
                    cheapest_first: s.cheapest_first,
                    dismatching: s.dismatching,
                    activity: s.activity,
                    selection: s.selection,
                    plan: s.plan,
                    learn: s.learn,
                    learn_factor: if s.learn_factor > 0 { s.learn_factor } else { options.learn_factor },
                    batch: if s.batch > 0 { s.batch as usize } else { options.batch },
                    grounding: s.grounding,
                    soft: s.soft,
                    subsumption: s.subsumption,
                    ..options
                };
                Some(Box::new(InstGen::new(r, options, using, problem, self.lambdas)))
            }
            Kind::Unit(o) => {
                let lifted = problem.lift(st)?;
                let mut r = Refutation::new(st, problem, config);
                let using = problem.using(r.st, o.axioms, self.lambdas, self.noext, self.selection);
                self.count(problem, &using, &mut r.stats);
                let units = Units::new(r.st, &lifted, r.bot, o, &using);
                let again: Option<Again<'a, Units>> = o.deepen.then(|| {
                    Box::new(move |st: &mut Store, old: &Units| old.deeper(st, &lifted, &using)) as _
                });
                Some(Box::new(Saturation::new(r, units, again)))
            }
            Kind::Eres(o) => {
                let lifted = problem.lift(st)?;
                let mut r = Refutation::new(st, problem, config);
                let using = problem.using(r.st, o.axioms, self.lambdas, self.noext, self.selection);
                self.count(problem, &using, &mut r.stats);
                let eres = Eres::new(r.st, &lifted, r.bot, o, &using);
                let again: Option<Again<'a, Eres>> = o.deepen.then(|| {
                    Box::new(move |st: &mut Store, old: &Eres| old.deeper(st, &lifted, &using)) as _
                });
                Some(Box::new(Saturation::new(r, eres, again)))
            }
        }
    }
}

impl fmt::Display for Strategy {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.name)
    }
}

/// What a saturation procedure (`unit`, `eres`) has come to.
pub enum Status {
    Running,
    Saturated,
    /// Refuted: the critical formulas that refute the input, and the
    /// equality lemmas they need.
    Refuted(Vec<Pair>, Vec<Vec<Lit>>),
}

/// A saturation procedure: it derives facts or clauses until `until`, a
/// refutation, or saturation.
pub trait Saturate {
    fn saturate(&mut self, st: &mut Store, until: Instant) -> Status;
    fn statistics(&self) -> String;
    /// As `Search::hints`.
    fn hints(&self, _st: &Store) -> Vec<Vec<Lit>> {
        Vec::new()
    }
    /// Told once, before the first step: when the search must end, if it
    /// has a time limit. A procedure may plan for it.
    fn deadline(&mut self, _end: Option<Instant>) {}
    /// The lambda terms it has made.
    fn lambdas(&self) -> &[Lambda] {
        &[]
    }
}

/// With deepening (`eres:deepen`, `unit:deepen`): from a procedure that
/// has run out of clauses, the same procedure again from the input, with
/// larger limits; none if its limits dropped nothing.
type Again<'a, S> = Box<dyn FnMut(&mut Store, &S) -> Option<S> + 'a>;

/// The search of a saturation procedure: the critical formulas of its
/// refutation make the SAT problem unsatisfiable.
struct Saturation<'a, S> {
    r: Refutation<'a>,
    procedure: S,
    /// The lambda terms of the procedure defined in the refutation.
    defined: usize,
    again: Option<Again<'a, S>>,
}

impl<'a, S: Saturate> Saturation<'a, S> {
    fn new(mut r: Refutation<'a>, mut procedure: S, again: Option<Again<'a, S>>) -> Self {
        r.add_inputs();
        procedure.deadline(r.config.deadline);
        Saturation { r, procedure, defined: 0, again }
    }

    /// With deepening, once the procedure has run out of clauses: start it
    /// again, if it can go further. The refutation keeps the lambda terms
    /// defined so far (the new procedure names its own afresh).
    fn deepen(&mut self) -> bool {
        let Some(again) = &mut self.again else { return false };
        let Some(next) = again(self.r.st, &self.procedure) else { return false };
        self.procedure = next;
        self.procedure.deadline(self.r.config.deadline);
        self.defined = 0;
        true
    }
}

impl<'a, S: Saturate> Search<'a> for Saturation<'a, S> {
    fn step(&mut self) -> Step {
        if self.r.config.expired() {
            return Step::Done(Outcome::Timeout);
        }
        self.r.stats.rounds += 1;
        let (pairs, lemmas) = match self.procedure.saturate(self.r.st, self.r.config.until(SLICE)) {
            Status::Running => return Step::Continue,
            Status::Saturated if self.deepen() => return Step::Continue,
            Status::Saturated => return Step::Stopped,
            Status::Refuted(pairs, lemmas) => (pairs, lemmas),
        };
        for l in &self.procedure.lambdas()[self.defined..] {
            self.r.define(l);
            self.defined += 1;
        }
        for p in pairs {
            self.r.add(p);
        }
        for l in lemmas {
            self.r.add_lemma(l);
        }
        match self.r.solve() {
            Some(false) if self.r.well_sorted() => Step::Done(Outcome::Proved),
            Some(false) => Step::Continue,
            None => Step::Done(Outcome::Timeout),
            Some(true) => {
                eprintln!("% the critical formulas of a refutation are satisfiable (a bug)");
                Step::Stopped
            }
        }
    }

    fn refutation(&mut self) -> &mut Refutation<'a> {
        &mut self.r
    }

    fn statistics(&self) -> String {
        self.procedure.statistics()
    }

    fn hints(&self) -> Vec<Vec<Lit>> {
        self.procedure.hints(self.r.st)
    }
}
