//! Runs the strategies side by side and reports the first answer.

use crate::clausify::Lit;
use crate::cli::Args;
use crate::problem::Problem;
use crate::proof;
use crate::refutation::{Config, Proof};
use crate::store::Store;
use crate::strategy::{Outcome, Search, Step};
use std::io::Write;
use std::process;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// The stack of a thread: terms and formulas are walked recursively.
pub const STACK: usize = 256 << 20;

/// Set once a final status is being printed.
static REPORTED: AtomicBool = AtomicBool::new(false);

/// Set once some strategy has a refutation (it is being certified): the
/// others then print no status of their own.
static PROVED: AtomicBool = AtomicBool::new(false);

/// Ends the process at the hard time limit, whatever it is doing. The
/// search stops by itself a little earlier; this is the safety net.
pub fn watchdog(name: String, limit: Duration) {
    std::thread::spawn(move || {
        std::thread::sleep(limit);
        let mut out = std::io::stdout().lock();
        if !REPORTED.swap(true, Ordering::SeqCst) {
            let _ = writeln!(out, "% SZS status Timeout for {name}");
            let _ = out.flush();
            process::exit(1);
        }
    });
}

/// What all the strategies share.
pub struct Run<'a> {
    pub args: &'a Args,
    pub problem: &'a Problem,
    pub config: &'a Config,
    pub start: Instant,
}

/// The answer of a strategy, and the figures to report with it.
struct Answer {
    outcome: Outcome,
    proof: Option<Proof>,
    statistics: String,
    /// With `--save-hints`, the clauses that the proof derived.
    hints: Vec<Vec<Lit>>,
}

impl Run<'_> {
    /// Runs the strategies, each on its own copy of the store, strategy k on
    /// thread k mod cores; the exit code. A list with times is a schedule:
    /// see `run_in_turn`.
    pub fn run(&self, st: Store) -> u8 {
        if self.timed() {
            return self.run_in_turn(st);
        }
        let cores = self.args.cores;
        let mut stores = vec![st; self.args.strategies.len()];
        let mut groups: Vec<Vec<(usize, &mut Store)>> = (0..cores).map(|_| Vec::new()).collect();
        for (k, st) in stores.iter_mut().enumerate() {
            groups[k % cores].push((k, st));
        }
        std::thread::scope(|scope| {
            for group in groups {
                std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(scope, move || self.run_group(group))
                    .expect("cannot start a thread");
            }
        });
        // every strategy stopped without an answer
        let gave_up =
            Answer { outcome: Outcome::GaveUp, proof: None, statistics: String::new(), hints: Vec::new() };
        self.report(None, &gave_up).unwrap_or(1)
    }

    /// Runs the strategies of a thread: the one furthest behind its share of
    /// the time takes the next step. The first one with an answer reports it
    /// and ends the process.
    fn run_group(&self, group: Vec<(usize, &mut Store)>) {
        struct Member<'a> {
            number: usize,
            search: Box<dyn Search<'a> + 'a>,
            /// Time used, over the strategy's share.
            used: f64,
        }
        let mut members: Vec<Member> = group
            .into_iter()
            .filter_map(|(number, st)| {
                let strategy = &self.args.strategies[number];
                let search = strategy.start(st, self.problem, self.config, self.args.instgen)?;
                Some(Member { number, search, used: 0.0 })
            })
            .collect();
        while let Some(i) = (0..members.len()).min_by(|&i, &j| members[i].used.total_cmp(&members[j].used)) {
            let m = &mut members[i];
            let t0 = Instant::now();
            let step = m.search.step();
            let share = self.args.shares.get(m.number).copied().filter(|&x| x > 0.0).unwrap_or(1.0);
            m.used += t0.elapsed().as_secs_f64() / share;
            match step {
                Step::Continue => {}
                Step::Stopped => {
                    members.remove(i);
                }
                Step::Done(outcome) => {
                    self.finish(m.number, &mut *m.search, outcome);
                    return; // another strategy reports
                }
            }
        }
    }

    /// Is the list a schedule, with times?
    fn timed(&self) -> bool {
        self.args.strategies.iter().any(|s| s.time().is_some())
    }

    /// Runs a schedule: each of the threads takes the next strategy of the
    /// list, on its own copy of the store, and runs it alone until it
    /// stops or its time is over; then it takes the next one. A strategy
    /// without a time runs until the end.
    fn run_in_turn(&self, st: Store) -> u8 {
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..self.args.cores {
                std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(scope, || self.take_turns(&st, &next))
                    .expect("cannot start a thread");
            }
        });
        let gave_up =
            Answer { outcome: Outcome::GaveUp, proof: None, statistics: String::new(), hints: Vec::new() };
        self.report(None, &gave_up).unwrap_or(1)
    }

    /// Runs the strategies of the schedule that `next` gives, one after the
    /// other, until one has an answer.
    fn take_turns(&self, st: &Store, next: &AtomicUsize) {
        loop {
            let number = next.fetch_add(1, Ordering::SeqCst);
            let Some(strategy) = self.args.strategies.get(number) else { return };
            // the time of the strategy counts from here, its start included
            let end = strategy.time().map(|t| Instant::now() + t);
            let deadline = match (self.config.deadline, end) {
                (Some(d), Some(e)) => Some(d.min(e)),
                (d, e) => d.or(e),
            };
            let config = Config { deadline, ..self.config.clone() };
            let mut st = st.clone();
            let Some(mut search) = strategy.start(&mut st, self.problem, &config, self.args.instgen) else {
                continue;
            };
            loop {
                match search.step() {
                    Step::Continue => {}
                    Step::Stopped => break,
                    // its time is over, not that of the run
                    Step::Done(Outcome::Timeout) if !self.config.expired() => break,
                    Step::Done(outcome) => {
                        // the proof is made in the time of the run
                        search.refutation().config = self.config;
                        self.finish(number, &mut *search, outcome);
                        return; // another strategy reports
                    }
                }
            }
        }
    }

    /// Reports the answer of a search and ends the process, unless another
    /// strategy reports.
    fn finish<'a>(&self, number: usize, search: &mut (dyn Search<'a> + 'a), outcome: Outcome) {
        if outcome == Outcome::Proved {
            PROVED.store(true, Ordering::SeqCst);
        }
        let answer = self.answer(search, outcome);
        // end the process at once: freeing the searches can take longer
        // than the margin left before the time limit
        if let Some(code) = self.report(Some((number, search.refutation().st)), &answer) {
            process::exit(code.into());
        }
    }

    fn answer<'a>(&self, search: &mut (dyn Search<'a> + 'a), outcome: Outcome) -> Answer {
        let statistics = search.statistics();
        let saved = outcome == Outcome::Proved && self.args.save_hints.is_some();
        let hints = if saved { search.hints() } else { Vec::new() };
        let r = search.refutation();
        let proof = (outcome == Outcome::Proved).then(|| r.proof());
        let statistics = format!(
            "% search: {statistics}\n\
             % stats: rounds {} instances {} core {} types {} atoms {} clauses {} terms {} checked {}\n\
             % time(ms): total {} sat {} certify {}\n\
             % inputs: kept {} of {}, levels {}, goals {}{}",
            r.stats.rounds,
            r.instances(),
            proof.as_ref().map_or(0, |p| p.core.len()),
            r.st.types.len(),
            r.atoms(),
            r.clauses(),
            r.st.terms.len(),
            proof.as_ref().map_or("-".into(), |p| p.checked.map_or("no".into(), |n| format!("yes({n})"))),
            self.start.elapsed().as_millis(),
            r.stats.sat_ms,
            r.stats.certify_ms,
            r.stats.kept,
            self.problem.inputs.len(),
            r.stats.levels,
            r.stats.goals,
            match self.problem.hints.len() {
                0 => String::new(),
                n => format!(", hints {n}"),
            },
        );
        Answer { outcome, proof, statistics, hints }
    }

    /// Prints the answer (of a strategy, with its store) and returns the
    /// exit code, unless someone else reports one.
    fn report(&self, winner: Option<(usize, &Store)>, answer: &Answer) -> Option<u8> {
        let mut out = std::io::stdout().lock();
        if answer.outcome != Outcome::Proved && PROVED.load(Ordering::SeqCst) {
            return None;
        }
        if REPORTED.swap(true, Ordering::SeqCst) {
            return None;
        }
        let status = match answer.outcome {
            Outcome::Proved if self.problem.has_conjecture() => "Theorem",
            Outcome::Proved => "Unsatisfiable",
            Outcome::GaveUp => "GaveUp",
            Outcome::Timeout => "Timeout",
        };
        println!("% SZS status {status} for {}", self.problem.name);
        if answer.outcome == Outcome::GaveUp {
            println!("% Every strategy stopped without an answer.");
        }
        if let (Some((_, st)), Some(proof), true) = (winner, &answer.proof, self.args.proof) {
            let problem = self.problem.with(&proof.defined);
            proof::print(st, problem.as_ref().unwrap_or(self.problem), proof);
        }
        if let (Some((k, st)), Some(file), Outcome::Proved) = (winner, &self.args.save_hints, answer.outcome)
        {
            let head = format!(
                "% the clauses derived by {} for its proof of {}\n",
                self.args.strategies[k], self.problem.name
            );
            if let Err(e) = std::fs::write(file, head + &hints_file(st, &answer.hints)) {
                eprintln!("epic: --save-hints {}: {e}", file.display());
            }
        }
        if let (Some((k, _)), true) = (winner, self.args.verbose) {
            let Args { strategies, cores, .. } = self.args;
            let s = if *cores > 1 { "s" } else { "" };
            let how = if self.timed() { "in turn" } else { "side by side" };
            println!(
                "% strategy: {}, {} of {} run {how} on {cores} thread{s}",
                strategies[k],
                k + 1,
                strategies.len()
            );
            println!("{}", answer.statistics);
        }
        let _ = out.flush();
        Some(if answer.outcome == Outcome::Proved { 0 } else { 1 })
    }
}

/// Clauses as a TPTP file that `--hints` reads: one `cnf` axiom each,
/// variables as `X0`, `X1`, ...
fn hints_file(st: &Store, clauses: &[Vec<Lit>]) -> String {
    let mut out = String::new();
    for (i, c) in clauses.iter().enumerate() {
        let lits: Vec<String> =
            c.iter().map(|&(a, s)| format!("{}{}", if s { "" } else { "~ " }, st.show_atom(a))).collect();
        out += &format!("cnf(hint{}, axiom, ({})).\n", i + 1, lits.join(" | "));
    }
    out
}
