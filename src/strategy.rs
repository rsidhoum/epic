//! The strategies: their names and settings on the command line, and what
//! they have in common.

use crate::clausify::Lit;
use crate::eres::{self, Eres};
use crate::fmb::{self, Fmb};
use crate::formulas::{self, Rewritten};
use crate::herbrand::{self, Herbrand};
use crate::hol::Lambda;
use crate::instgen::{self, Comb, InstGen};
use crate::model::Checked;
use crate::order;
use crate::problem::{Problem, Using};
use crate::refutation::{Config, Pair, Refutation, Stats};
use crate::sine;
use crate::store::Store;
use crate::translate::Lifted;
use crate::unit::{self, Units};
use std::fmt;
use std::time::{Duration, Instant};

/// The time that `unit`, `eres`, `herbrand` and `fmb` run before they give
/// way (`fmb` calls the SAT solver for four times as long).
pub(crate) const SLICE: Duration = Duration::from_millis(20);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Proved,
    /// A finite model, checked (`Search::model`).
    Satisfiable,
    /// Every strategy stopped without an answer.
    GaveUp,
    Timeout,
    /// The process is over its memory limit (`--memory-limit`); no search
    /// answers it.
    MemoryOut,
}

/// The result of one step of a search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Step {
    Continue,
    Done(Outcome),
    /// This search can do nothing more, which proves nothing: why, for
    /// `--verbose`.
    Stopped(&'static str),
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
    /// Once it has answered `Satisfiable`: the model, which only
    /// `model::check` makes.
    fn model(&mut self) -> Option<Checked> {
        None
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

/// The searches for models (`models` in a list of strategies), for
/// first-order problems without equality, and with it: herbrand does
/// not take equality.
pub const MODELS: [&str; 2] = ["fmb", "herbrand"];
pub const MODELS_EQUALITY: [&str; 1] = ["fmb"];

/// A strategy with its settings, written as `unit:neg:w48:r8`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Strategy {
    name: String,
    kind: Kind,
    /// Try the lambda templates of a higher-order problem (`lam`).
    lambdas: bool,
    /// Leave its extensionality axioms out (`noext`).
    noext: bool,
    /// Every symbol weighs 1 in the order on terms, also those that an
    /// input equation defines (`nodw`).
    flat_weights: bool,
    /// The order on terms (`lpo`), the weights of the symbols and their
    /// precedence (`kw=rare`, `kwc2`, `prec=rare+goal`, ...).
    order: order::Settings,
    /// The rewritings of the input formulas before the search.
    formulas: formulas::Settings,
    /// Leave out the axioms that the selection does not take (`sine`,
    /// `sine15`, `sd2`, `sg5`); without a conjecture, guess the goal
    /// (`gtg`, `gtgp2`, `gtgs3`); leave out the unused definitions
    /// (`updr`).
    selection: sine::Selection,
    /// Stop after this time (`eres:sos@0.5`, in seconds): the strategy is
    /// a slice of a schedule.
    time: Option<Duration>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    InstGen(instgen::Settings),
    Unit(unit::Options),
    Eres(eres::Options),
    Herbrand(herbrand::Options),
    Fmb(fmb::Options),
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
        // a time comes after the last `@`, which may also mark a class of
        // clauses in a queue plan (`q=4w@neg`), never a number
        let (body, time) = match name.rsplit_once('@') {
            Some((body, t)) if t.bytes().all(|b| b.is_ascii_digit() || b == b'.') => {
                let t: f64 = t.parse().ok().filter(|&t| t > 0.0)?;
                (body, Some(Duration::try_from_secs_f64(t).ok()?))
            }
            _ => (name, None),
        };
        let (base, settings) = body.split_once(':').map_or((body, None), |(b, s)| (b, Some(s)));
        let mut kind = match base {
            "fifo" => Kind::InstGen(instgen::Settings::default()),
            "cost" => Kind::InstGen(instgen::Settings { cheapest_first: true, ..Default::default() }),
            "unit" => Kind::Unit(unit::Options::default()),
            "eres" => Kind::Eres(eres::Options::default()),
            "herbrand" => Kind::Herbrand(herbrand::Options::default()),
            "fmb" => Kind::Fmb(fmb::Options::default()),
            _ => return None,
        };
        let (mut lambdas, mut noext, mut flat_weights) = (false, false, false);
        let mut order = order::Settings::default();
        let mut formulas = formulas::Settings::default();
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
                "nodw" => {
                    flat_weights = true;
                    true
                }
                _ if order.set(s) => true,
                _ if formulas.set(s) => true,
                _ if selection.set(s) => true,
                _ => match &mut kind {
                    Kind::InstGen(o) => o.set(s),
                    Kind::Unit(o) => o.set(s),
                    Kind::Eres(o) => o.set(s),
                    Kind::Herbrand(o) => o.set(s),
                    Kind::Fmb(o) => o.set(s),
                },
            };
            if !known {
                return None;
            }
        }
        // a search for models takes every input as it is
        let whole = !lambdas
            && !noext
            && selection == sine::Selection::default()
            && formulas == formulas::Settings::default();
        if matches!(kind, Kind::Herbrand(_) | Kind::Fmb(_)) && !whole {
            return None;
        }
        Some(Strategy {
            name: name.to_string(),
            kind,
            lambdas,
            noext,
            flat_weights,
            order,
            formulas,
            selection,
            time,
        })
    }

    /// The time after which it stops, if it has one.
    pub fn time(&self) -> Option<Duration> {
        self.time
    }

    /// The same strategy with another time, or none; its name says it.
    pub fn with_time(&self, time: Option<Duration>) -> Strategy {
        let body = match self.time {
            Some(_) => self.name.rsplit_once('@').map_or(&*self.name, |(body, _)| body),
            None => &self.name,
        };
        let name = match time {
            Some(t) => format!("{body}@{}", t.as_secs_f64()),
            None => body.to_string(),
        };
        Strategy { name, time, ..self.clone() }
    }

    /// The strategy as a string, its settings in a fixed order, the default
    /// ones left out: `parse` reads it as the same strategy.
    pub fn canonical(&self) -> String {
        let (name, settings) = match self.kind {
            Kind::InstGen(s) => s.settings(),
            Kind::Unit(o) => ("unit", o.settings()),
            Kind::Eres(o) => ("eres", o.settings()),
            Kind::Herbrand(o) => ("herbrand", o.settings()),
            Kind::Fmb(o) => ("fmb", o.settings()),
        };
        let common = [(self.lambdas, "lam"), (self.noext, "noext"), (self.flat_weights, "nodw")];
        let common = common.iter().filter(|c| c.0).map(|c| c.1.to_string()).chain(self.order.settings());
        let all = common.chain(self.formulas.settings()).chain(self.selection.settings()).chain(settings);
        let text = std::iter::once(name.to_string()).chain(all).collect::<Vec<_>>().join(":");
        match self.time {
            Some(t) => format!("{text}@{}", t.as_secs_f64()),
            None => text,
        }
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
        if self.flat_weights {
            st.flat_weights();
        }
        let mut rewritten = formulas::rewrite(st, problem, self.formulas, config);
        match self.kind {
            Kind::InstGen(s) => {
                let mut r = Refutation::new(st, problem, config);
                // with `res`, eres reads the formulas of the search too,
                // lifted; a higher-order problem gets the search alone
                let lifted = match &rewritten {
                    _ if s.res == 0 || problem.sorts.is_some() => None,
                    Some(p) => p.lift(r.st),
                    None => problem.lift(r.st),
                };
                search(&mut r, rewritten);
                let using = problem.using(r.st, s.axioms, self.lambdas, self.noext, self.selection);
                r.stats.order = self.order.apply(r.st, problem, &using, !self.flat_weights);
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
                    max_weight: if s.max_weight > 0 { s.max_weight } else { options.max_weight },
                    age_ratio: s.age_ratio.map_or(options.age_ratio, |n| n as usize),
                    grounding: s.grounding,
                    sorts: s.sorts,
                    soft: s.soft,
                    subsumption: s.subsumption,
                    model: s.model,
                    nofacts: s.nofacts,
                };
                if let Some(lifted) = lifted {
                    // the default eres, a turn of `res` given clauses
                    let o = eres::Options { satcheck: s.res, axioms: s.axioms, ..Default::default() };
                    let eres = Eres::new(r.st, &lifted, r.bot, o, &using, config.deadline);
                    let ig = InstGen::new(r, options, using, problem, self.lambdas);
                    return Some(Box::new(Comb::new(ig, eres)));
                }
                Some(Box::new(InstGen::new(r, options, using, problem, self.lambdas)))
            }
            Kind::Unit(o) => {
                let lifted = lift(st, problem, &mut rewritten)?;
                let mut r = Refutation::new(st, problem, config);
                search(&mut r, rewritten);
                let using = problem.using(r.st, o.axioms, self.lambdas, self.noext, self.selection);
                r.stats.order = self.order.apply(r.st, problem, &using, !self.flat_weights);
                self.count(problem, &using, &mut r.stats);
                let units = Units::new(r.st, &lifted, r.bot, o, &using);
                let again: Option<Again<'a, Units>> = o.deepen.then(|| {
                    Box::new(move |st: &mut Store, old: &Units| old.deeper(st, &lifted, &using)) as _
                });
                Some(Box::new(Saturation::new(r, units, again)))
            }
            Kind::Eres(o) => {
                let lifted = lift(st, problem, &mut rewritten)?;
                let mut r = Refutation::new(st, problem, config);
                search(&mut r, rewritten);
                let using = problem.using(r.st, o.axioms, self.lambdas, self.noext, self.selection);
                r.stats.order = self.order.apply(r.st, problem, &using, !self.flat_weights);
                self.count(problem, &using, &mut r.stats);
                let end = r.config.deadline;
                let eres = Eres::new(r.st, &lifted, r.bot, o, &using, end);
                let again: Option<Again<'a, Eres>> = o.deepen.then(|| {
                    Box::new(move |st: &mut Store, old: &Eres| old.deeper(st, &lifted, &using, end)) as _
                });
                Some(Box::new(Saturation::new(r, eres, again)))
            }
            Kind::Herbrand(o) => {
                let mut search = Herbrand::new(st, problem, config, o)?;
                let r = search.refutation();
                let using = problem.using(r.st, false, false, false, self.selection);
                self.count(problem, &using, &mut r.stats);
                Some(Box::new(search))
            }
            Kind::Fmb(o) => {
                let mut search = Fmb::new(st, problem, config, o)?;
                let r = search.refutation();
                let using = problem.using(r.st, false, false, false, self.selection);
                self.count(problem, &using, &mut r.stats);
                Some(Box::new(search))
            }
        }
    }
}

/// The input formulas lifted as the search reads them: rewritten, if they
/// are (if the rewritten ones do not lift, the search reads the input
/// formulas).
fn lift(st: &mut Store, problem: &Problem, rewritten: &mut Option<Rewritten>) -> Option<Vec<Lifted>> {
    if let Some(lifted) = rewritten.as_ref().and_then(|p| p.lift(st)) {
        return Some(lifted);
    }
    *rewritten = None;
    problem.lift(st)
}

/// The search reads the rewritten input formulas, if any.
fn search(r: &mut Refutation, rewritten: Option<Rewritten>) {
    if let Some(p) = rewritten {
        r.set_search(p.search, p.links);
        r.stats.formulas = Some(p.counts);
    }
}

impl fmt::Display for Strategy {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.name)
    }
}

/// What a saturation procedure (`unit`, `eres`) has come to.
pub enum Status {
    /// At the end of the slice: the search goes on, or times out once the
    /// deadline is past.
    Running,
    /// It can go no further: the search stops, or with deepening starts
    /// again.
    Saturated,
    /// Refuted: the critical formulas that refute the input, and the
    /// equality lemmas they need.
    Refuted(Vec<Pair>, Vec<Vec<Lit>>),
    /// Critical formulas to add to the SAT problem, which is then solved
    /// with at most this many conflicts: if it is unsatisfiable, that is a
    /// refutation; else the search goes on.
    Check(Vec<Pair>, i32),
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
    /// Told before the first step: when the search must end, if it has a
    /// time limit. A procedure may plan for it.
    fn deadline(&mut self, _end: Option<Instant>) {}
    /// The lambda terms it has made.
    fn lambdas(&self) -> &[Lambda] {
        &[]
    }
    /// Once it has come to `Saturated`: what is left, for `--verbose`.
    fn stopped(&self) -> &'static str {
        "nothing left to derive"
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

    /// Define in the refutation the lambda terms that the procedure made
    /// since the last call: its critical formulas may mention them.
    fn define_lambdas(&mut self) {
        for l in &self.procedure.lambdas()[self.defined..] {
            self.r.define(l);
            self.defined += 1;
        }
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
            // with deepening too: what was left out, deepening cannot raise
            Status::Saturated => return Step::Stopped(self.procedure.stopped()),
            Status::Refuted(pairs, lemmas) => (pairs, lemmas),
            Status::Check(pairs, conflicts) => {
                self.define_lambdas();
                for p in pairs {
                    self.r.add(p);
                }
                return match self.r.solve_limited(conflicts) {
                    Some(false) if self.r.well_sorted() => Step::Done(Outcome::Proved),
                    None if self.r.config.expired() => Step::Done(Outcome::Timeout),
                    // satisfiable, out of conflicts, or not well sorted
                    _ => Step::Continue,
                };
            }
        };
        self.define_lambdas();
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
                Step::Stopped("the critical formulas of a refutation are satisfiable (a bug)")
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

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// Strategies with every setting of every search; `crate::documented`
    /// checks that they use every setting of docs/strategies.md.
    pub(crate) fn every_setting() -> Vec<String> {
        let mut all: Vec<String> = [
            "fifo",
            "cost",
            "fifo:axioms",
            "cost:axioms:lam:noext",
            "unit:w48:v5:r8",
            "unit:neg:sos:axioms",
            "unit:q=4w/1age",
            "unit:neg:q=2far.w/2w@neg/1age@-goal",
            "unit:fw2:vw0:ew3:pm15:ml20:cm20:nwc30",
            "eres:w500:a3",
            "eres:a12",
            "eres:nosel",
            "eres:s-22:nosel",
            "eres:smax3:spos1",
            "eres:head:after:depth",
            "eres:head:depth:a7",
            "eres:q=1age/4w@neg/4w@-neg",
            "eres:q=2depth.w/3-age@-neg/1w@neg",
            "eres:q=1age/2unit.w/2horn.lits.w/1-depth.w",
            "eres:q=1maxlit.vars/1-plits@-ground/1sym.far@pos/0w",
            "eres:fw2:vw0:ew3:pm15:ml20:cm20:nwc30",
            "eres:wait:sos",
            "eres:sost:axioms:pattern",
            "eres:fsr:cond:bs:bsr:orphans",
            "eres:ac",
            "eres:etr:ac",
            "eres:irw",
            "eres:fsd:irw",
            "eres:nosel:idx=fv",
            "eres:udel",
            "eres:kdel",
            "eres:avatar:udel:kdel",
            "eres:contract500",
            "eres:avatar:udel:contract100",
            "eres:lam:noext",
            "eres:sine",
            "eres:sine15",
            "eres:sd2",
            "eres:sine20:sd3:sg5",
            "eres:gtg",
            "eres:gtgp2",
            "eres:gtgs3:gtgp1",
            "eres:gtgp",
            "unit:gtgs",
            "eres:updr",
            "unit:sine:gtg:updr",
            "fifo:dism:soft:subs",
            "cost:axioms:dism:act500",
            "fifo:act50",
            "fifo:sel=+prop+sign+ground-num_var-num_symb",
            "cost:sel=-sign:gt=cmax",
            "fifo:q=4depth.w/1age",
            "cost:q=1age/2w@goal",
            "fifo:learn500:lf3:batch256",
            "cost:learn500:lf3:batch256:soft:subs",
            "fifo:w100:r3",
            "cost:r0:w2000:q=1age/2w@goal",
            "fifo:gt=new",
            "fifo:gt=min",
            "fifo:model",
            "cost:model:dism",
            "fifo:nofacts",
            "cost:dism:nofacts",
            "fifo:res100",
            "cost:axioms:res10",
            "fifo:gts",
            "cost:gts:gt=max",
            "fifo:gts:model",
            "unit:seed7:rq",
            "unit:act2000:lrs",
            "unit:lrs20:deepen",
            "unit:lvage:pure",
            "unit:q=1age/4level.w@lv2",
            "unit:q=1rnd/4w:seed3",
            "eres:seed3:rq",
            "eres:act2000:keep200000",
            "eres:lrs",
            "eres:lrs5:deepen",
            "eres:wait:lvage",
            "eres:q=1age/4hint.w/4w",
            "eres:q=1level.w/1age@lv0/2lv12.w@-lv1",
            "eres:q=1rnd/1w",
            "eres:pure:bce:semf",
            "eres:pe",
            "eres:pe5:prep",
            "eres:urr:flr:nores",
            "eres:satcheck",
            "eres:satcheck20:fsr",
            "eres:gs:prep",
            "eres:gsi:pe",
            "eres:probe:gsi:gs",
            "eres:avatar:fsr:bs",
            "eres:avatar:avsoft",
            "eres:avatar:avsoft:q=1age/4core.w@neg/4core.w@-neg",
            "fifo:sg4:lam",
            "eres:nodw",
            "unit:neg:nodw",
            "cost:nodw:axioms",
            "eres:kw=arity2",
            "unit:kw=rare:kwc1",
            "fifo:kw=common:kwe3",
            "eres:nodw:kwc2:kwe4",
            "eres:prec=rare",
            "unit:prec=revarity-eps",
            "fifo:prec=common+goal",
            "eres:prec=occ+const-goal+eps:kw=rare",
            "cost:prec=revocc",
            "unit:prec=arity+eps",
            "eres:lpo",
            "unit:lpo:prec=rare-goal",
            "cost:lpo:nodw",
            "eres:ord=auto",
            "unit:ord=auto:kw=common",
            "unit:ord=auto:prec=arity",
            "fifo:lpo:ord=auto:prec=occ",
            "eres:lcm=predicate",
            "eres:nosel:lcm=reverse:lpo",
            "eres:lcm=standard",
            "eres:sos@0.5",
            "fifo@2",
            "unit:neg:q=2far.w/2w@neg/1age@-goal@1.25",
            "fifo:simp",
            "eres:ms",
            "unit:neg:simp:ms",
            "unit:defimp",
            "cost:axioms:simp:ms:defimp:updr",
            "eres:nodw:simp:sine",
            "eres:nm4",
            "eres:nm2:pe:fsr",
            "eres:split",
            "eres:nosel:split:nm4:prep",
            "eres:tgt",
            "eres:ins",
            "eres:ins10",
            "eres:tgt:ins3",
            "herbrand",
            "herbrand:i50",
            "herbrand:nodw@2",
            "herbrand:sorts",
            "herbrand:sorts:i50",
            "fmb",
            "fmb:m4:i10",
            "fmb:i0@1",
            "fmb:sorts",
            "fmb:sorts:m4:i10",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        for n in [0, 1, 2, 3, 4, 10, 11, 20, 21, 22, 1002, 1003, 1004, 1010, 1011] {
            all.push(format!("eres:s{n}"));
            all.push(format!("eres:s-{n}"));
        }
        let lists =
            DEFAULT.iter().chain(&EQUALITY).chain(&HIGHER_ORDER).chain(&MODELS).chain(&MODELS_EQUALITY);
        all.extend(lists.map(|s| s.to_string()));
        all
    }

    #[test]
    fn every_setting_survives_the_round_trip() {
        for s in every_setting() {
            let strategy = Strategy::parse(&s).unwrap_or_else(|| panic!("{s} is no strategy"));
            let text = strategy.canonical();
            let back = Strategy::parse(&text).unwrap_or_else(|| panic!("{s}: {text} is no strategy"));
            assert_eq!(Strategy { name: s.clone(), ..back }, strategy, "{s} written {text}");
            assert_eq!(back.canonical(), text);
        }
        // the lists keep their names, and defaults are left out
        for s in DEFAULT.iter().chain(&EQUALITY).chain(&HIGHER_ORDER) {
            assert_eq!(Strategy::parse(s).unwrap().canonical(), *s);
        }
        assert_eq!(Strategy::parse("eres:s22:w1000:a1:gtg").unwrap().canonical(), "eres:gtgp1:gtgs1:a1");
        assert_eq!(Strategy::parse("eres:prec=arity").unwrap().canonical(), "eres");
        assert_eq!(
            Strategy::parse("unit:prec=arity:ord=auto").unwrap().canonical(),
            "unit:ord=auto:prec=arity"
        );
        assert_eq!(Strategy::parse("eres:lcm=standard").unwrap().canonical(), "eres");
        assert_eq!(Strategy::parse("eres:idx=trees").unwrap().canonical(), "eres");
        assert!(Strategy::parse("eres:kwc65536:kwe65536").is_some());
        for bad in [
            "eres:prec=",
            "eres:prec=rare+",
            "eres:prec=rare+goal-goal",
            "eres:prec=+eps",
            "eres:kwc0",
            "eres:kwc65537",
            "eres:kwe65537",
            "eres:lcm=",
            "eres:idx=",
            "eres:idx=ct",
            "unit:lcm=predicate",
        ] {
            assert_eq!(Strategy::parse(bad), None, "{bad}");
        }
    }

    #[test]
    fn times_are_read() {
        let time = |s: &str| Strategy::parse(s).map(|s| s.time());
        assert_eq!(time("eres:sos@0.5"), Some(Some(Duration::from_millis(500))));
        assert_eq!(time("eres:q=1age/4w@neg"), Some(None));
        assert_eq!(time("eres:q=1age/4w@neg@3"), Some(Some(Duration::from_secs(3))));
        for bad in ["eres@", "eres@0", "eres@1.2.3", "eres@x", "eres@1e3", "eres@99999999999999999999999"] {
            assert_eq!(time(bad), None, "{bad}");
        }
        let s = Strategy::parse("eres:q=1age/4w@neg@0.25").unwrap();
        let twice = s.with_time(Some(Duration::from_millis(500)));
        assert_eq!((twice.to_string(), twice.time()), ("eres:q=1age/4w@neg@0.5".into(), Some(500 * MS)));
        assert_eq!(twice.with_time(None).to_string(), "eres:q=1age/4w@neg");
        assert_eq!(Strategy::parse("eres").unwrap().with_time(Some(2 * MS)).to_string(), "eres@0.002");
    }

    const MS: Duration = Duration::from_millis(1);

    /// The searches for models take every input: no selection, no
    /// settings of higher-order problems.
    #[test]
    fn model_searches_take_every_input() {
        let bad = ["herbrand:updr", "herbrand:sine", "herbrand:lam", "herbrand:noext", "herbrand:gtg"];
        for bad in bad.into_iter().chain(["fmb:sine", "fmb:updr", "fmb:lam", "fmb:noext", "fmb:sd2"]) {
            assert_eq!(Strategy::parse(bad), None, "{bad}");
        }
    }

    /// Every setting that the usage text describes is in the test above.
    #[test]
    fn the_test_has_every_setting() {
        let all = every_setting();
        let text =
            [instgen::SETTINGS, unit::SETTINGS, eres::SETTINGS, herbrand::SETTINGS, fmb::SETTINGS].concat();
        for line in text.lines().filter(|l| !l.starts_with(' ')) {
            let head = line.split([' ', ',']).next().unwrap();
            let (base, setting) = head.split_once(':').unwrap();
            let used = |s: &&String| {
                let mut parts = s.split(':');
                parts.next() == Some(base)
                    && parts.any(|x| {
                        let number = |name: &str| {
                            x.strip_prefix(name)
                                .is_some_and(|n| n.trim_start_matches('-').parse::<u32>().is_ok())
                        };
                        match setting.strip_suffix('N') {
                            _ if setting.contains('=') => {
                                x.starts_with(&setting[..=setting.find('=').unwrap()])
                            }
                            Some(name) => number(name),
                            None => x == setting,
                        }
                    })
            };
            assert!(all.iter().any(|s| used(&s)), "{head} is not tested");
        }
    }
}
