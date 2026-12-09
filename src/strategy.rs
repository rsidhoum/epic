//! The strategies: their names and settings on the command line, and what
//! they have in common.

use crate::clausify::Lit;
use crate::eres::{self, Eres};
use crate::hol::Lambda;
use crate::instgen::{self, InstGen};
use crate::problem::Problem;
use crate::refutation::{Config, Pair, Refutation};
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    InstGen { cheapest_first: bool, axioms: bool },
    Unit(unit::Options),
    Eres(eres::Options),
}

impl Strategy {
    pub fn parse(name: &str) -> Option<Self> {
        let (base, settings) = name.split_once(':').map_or((name, None), |(b, s)| (b, Some(s)));
        let mut kind = match base {
            "fifo" => Kind::InstGen { cheapest_first: false, axioms: false },
            "cost" => Kind::InstGen { cheapest_first: true, axioms: false },
            "unit" => Kind::Unit(unit::Options::default()),
            "eres" => Kind::Eres(eres::Options::default()),
            _ => return None,
        };
        let (mut lambdas, mut noext) = (false, false);
        for s in settings.into_iter().flat_map(|s| s.split(':')) {
            if s == "lam" {
                lambdas = true;
                continue;
            }
            if s == "noext" {
                noext = true;
                continue;
            }
            let number = s.get(1..).and_then(|n| n.parse::<u32>().ok());
            match (&mut kind, s.chars().next()?, number) {
                (Kind::InstGen { axioms, .. }, _, None) if s == "axioms" => *axioms = true,
                (Kind::Unit(o), _, None) => match s {
                    "neg" => o.negative = true,
                    "size" => o.by_size = true,
                    "lazy" => o.lazy = true,
                    "axioms" => o.axioms = true,
                    _ => return None,
                },
                (Kind::Unit(o), 'w', Some(n)) => o.max_weight = n,
                (Kind::Unit(o), 'r', Some(n)) => o.ratio = n as usize,
                (Kind::Unit(o), 'v', Some(n)) => o.max_vars = n,
                (Kind::Eres(o), _, None) => match s {
                    "nosel" => o.select = false,
                    "head" => o.head = true,
                    "depth" => o.depth = true,
                    "pattern" => o.pattern = true,
                    "axioms" => o.axioms = true,
                    _ => return None,
                },
                (Kind::Eres(o), 'w', Some(n)) => o.max_weight = n,
                (Kind::Eres(o), 'a', Some(n)) => o.age = (n as u64).min(9),
                _ => return None,
            }
        }
        Some(Strategy { name: name.to_string(), kind, lambdas, noext })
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
            Kind::InstGen { cheapest_first, axioms } => {
                let r = Refutation::new(st, problem, config);
                let using = problem.using(r.st, axioms, self.lambdas, self.noext);
                let options = instgen::Options { cheapest_first, ..options };
                Some(Box::new(InstGen::new(r, options, using, problem, self.lambdas)))
            }
            Kind::Unit(o) => {
                let lifted = problem.lift(st)?;
                let r = Refutation::new(st, problem, config);
                let using = problem.using(r.st, o.axioms, self.lambdas, self.noext);
                let units = Units::new(r.st, &lifted, r.bot, o, &using);
                Some(Box::new(Saturation::new(r, units)))
            }
            Kind::Eres(o) => {
                let lifted = problem.lift(st)?;
                let r = Refutation::new(st, problem, config);
                let using = problem.using(r.st, o.axioms, self.lambdas, self.noext);
                let eres = Eres::new(r.st, &lifted, r.bot, o, &using);
                Some(Box::new(Saturation::new(r, eres)))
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
    /// The lambda terms it has made.
    fn lambdas(&self) -> &[Lambda] {
        &[]
    }
}

/// The search of a saturation procedure: the critical formulas of its
/// refutation make the SAT problem unsatisfiable.
struct Saturation<'a, S> {
    r: Refutation<'a>,
    procedure: S,
    /// The lambda terms defined in the refutation.
    defined: usize,
}

impl<'a, S: Saturate> Saturation<'a, S> {
    fn new(mut r: Refutation<'a>, procedure: S) -> Self {
        r.add_inputs();
        Saturation { r, procedure, defined: 0 }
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
}
