//! Runs the strategies side by side and reports the first answer.

use crate::answers;
use crate::clausify::Lit;
use crate::cli::Args;
use crate::model::Checked;
use crate::problem::Problem;
use crate::processes;
use crate::proof;
use crate::refutation::{Config, Proof, Refutation};
use crate::store::{Store, TermId};
use crate::strategy::{Outcome, Search, Step, Strategy};
use crate::tptp::Role;
use rustc_hash::FxHashSet;
use std::io::Write;
use std::process;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

/// The stack of a thread: terms and formulas are walked recursively.
pub const STACK: usize = 256 << 20;

/// Set once a final status is being printed.
static REPORTED: AtomicBool = AtomicBool::new(false);

/// Set once some strategy has a refutation (it is being certified): the
/// others then print no status of their own.
static PROVED: AtomicBool = AtomicBool::new(false);

/// With -v: what each strategy that stopped without an answer says of
/// itself (how it was run, why it stopped, its statistics), in order.
static STOPS: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// Why a strategy that does not apply to the problem stops at once.
const NOT_FOR: &str = "not for this problem";

/// How often a thread reads the memory of the process, with a memory limit.
const MEMORY_EVERY: Duration = Duration::from_millis(10);

/// May the caller print the final status? Only the first one may.
pub fn claim_report() -> bool {
    !REPORTED.swap(true, Ordering::SeqCst)
}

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
    /// For the searches: they stop at its deadline, the soft time limit.
    pub config: &'a Config,
    /// For the proofs: made and checked until its deadline, after the
    /// searches' when a soft time limit is set.
    pub check: &'a Config,
    pub start: Instant,
}

/// The answer of a strategy, and the figures to report with it.
struct Answer {
    outcome: Outcome,
    proof: Option<Proof>,
    statistics: String,
    /// With `--save-hints`, the clauses that the proof derived.
    hints: Vec<Vec<Lit>>,
    /// The model of a satisfiable answer.
    model: Option<Checked>,
    /// With `--answers`, after a proof: the tuples of the answer to the
    /// conjecture, checked, or why there is none.
    answers: Option<Result<Vec<Vec<TermId>>, &'static str>>,
}

impl<'r> Run<'r> {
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
        let gave_up = Answer {
            outcome: Outcome::GaveUp,
            proof: None,
            statistics: String::new(),
            hints: Vec::new(),
            model: None,
            answers: None,
        };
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
                let Some(search) = strategy.start(st, self.problem, self.config, self.args.instgen) else {
                    self.stopped(number, strategy, None, NOT_FOR);
                    return None;
                };
                Some(Member { number, search, used: 0.0 })
            })
            .collect();
        let mut read = Instant::now();
        while let Some(i) = (0..members.len()).min_by(|&i, &j| members[i].used.total_cmp(&members[j].used)) {
            let m = &mut members[i];
            let t0 = Instant::now();
            let step = m.search.step();
            let share = self.args.shares.get(m.number).copied().filter(|&x| x > 0.0).unwrap_or(1.0);
            m.used += t0.elapsed().as_secs_f64() / share;
            match step {
                Step::Continue if !self.over_memory(&mut read) => {}
                // the memory is that of the process: the run ends
                Step::Continue => {
                    let strategy = &self.args.strategies[m.number];
                    self.finish(m.number, strategy, &mut *m.search, Outcome::MemoryOut);
                    return; // another strategy reports
                }
                Step::Stopped(why) => {
                    self.stopped(m.number, &self.args.strategies[m.number], Some(&mut *m.search), why);
                    members.remove(i);
                }
                Step::Done(outcome) => {
                    let strategy = &self.args.strategies[m.number];
                    self.finish(m.number, strategy, &mut *m.search, outcome);
                    return; // another strategy reports
                }
            }
        }
    }

    /// With -v, keeps what a strategy that stopped without an answer says
    /// of itself, to be printed if the run gives up: how it was run, why
    /// it stopped, and the statistics of its search if it started.
    fn stopped<'a>(
        &self,
        number: usize,
        strategy: &Strategy,
        search: Option<&mut (dyn Search<'a> + 'a)>,
        why: &str,
    ) {
        if !self.args.verbose {
            return;
        }
        let mut text = format!("% stopped: {}: {why}", self.how_run(number, strategy));
        if let Some(search) = search {
            let statistics = search.statistics();
            text += &format!("\n{}", self.statistics(statistics, search.refutation(), None));
        }
        STOPS.lock().unwrap_or_else(|e| e.into_inner()).push(text);
    }

    /// Is the process over the memory limit? A thread reads its resident
    /// memory at most every `MEMORY_EVERY`; `last`: when it last did.
    fn over_memory(&self, last: &mut Instant) -> bool {
        let Some(mb) = self.args.memory_limit else { return false };
        if last.elapsed() < MEMORY_EVERY {
            return false;
        }
        *last = Instant::now();
        processes::resident("self").is_some_and(|kb| kb > mb.saturating_mul(1024))
    }

    /// Is the list a schedule, with times?
    fn timed(&self) -> bool {
        self.args.strategies.iter().any(|s| s.time().is_some())
    }

    /// Runs a schedule: each of the threads takes the next strategy of the
    /// list (`Turns`), on its own copy of the store, and runs it alone
    /// until it stops or its time is over; then it takes the next one. A
    /// strategy without a time runs until the end.
    fn run_in_turn(&self, st: Store) -> u8 {
        let turns = Turns::new(&self.args.strategies, self.args.repeat);
        std::thread::scope(|scope| {
            for _ in 0..self.args.cores {
                std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(scope, || self.take_turns(&st, &turns))
                    .expect("cannot start a thread");
            }
        });
        let gave_up = Answer {
            outcome: Outcome::GaveUp,
            proof: None,
            statistics: String::new(),
            hints: Vec::new(),
            model: None,
            answers: None,
        };
        self.report(None, &gave_up).unwrap_or(1)
    }

    /// Runs the strategies that `turns` gives, one after the other, until
    /// one has an answer.
    fn take_turns(&self, st: &Store, turns: &Turns) {
        while let Some((number, strategy)) = turns.wait() {
            // the time of the strategy counts from here, its start included
            let end = strategy.time().map(|t| Instant::now() + t);
            let deadline = match (self.config.deadline, end) {
                (Some(d), Some(e)) => Some(d.min(e)),
                (d, e) => d.or(e),
            };
            let config = Config { deadline, ..self.config.clone() };
            let mut st = st.clone();
            let Some(mut search) = strategy.start(&mut st, self.problem, &config, self.args.instgen) else {
                self.stopped(number, &strategy, None, NOT_FOR);
                turns.stopped(number, false);
                continue;
            };
            let mut read = Instant::now();
            loop {
                match search.step() {
                    Step::Continue if !self.over_memory(&mut read) => {}
                    // the memory is that of the process: the run ends
                    Step::Continue => {
                        self.finish(number, &strategy, &mut *search, Outcome::MemoryOut);
                        return; // another strategy reports
                    }
                    Step::Stopped(why) => {
                        self.stopped(number, &strategy, Some(&mut *search), why);
                        turns.stopped(number, false);
                        break;
                    }
                    // its time is over, not that of the run
                    Step::Done(Outcome::Timeout) if !self.config.expired() => {
                        self.stopped(number, &strategy, Some(&mut *search), "its time is over");
                        turns.stopped(number, true);
                        break;
                    }
                    Step::Done(outcome) => {
                        self.finish(number, &strategy, &mut *search, outcome);
                        return; // another strategy reports
                    }
                }
            }
        }
    }

    /// Reports the answer of a search and ends the process, unless another
    /// strategy reports.
    fn finish<'a>(
        &self,
        number: usize,
        strategy: &Strategy,
        search: &mut (dyn Search<'a> + 'a),
        outcome: Outcome,
    ) where
        'r: 'a,
    {
        if outcome == Outcome::Proved {
            PROVED.store(true, Ordering::SeqCst);
        }
        // the proof is made in the time of the run, not of the search or
        // its slice
        search.refutation().config = self.check;
        let answer = self.answer(search, outcome);
        // end the process at once: freeing the searches can take longer
        // than the margin left before the time limit
        if let Some(code) = self.report(Some((number, strategy, search.refutation().st)), &answer) {
            process::exit(code.into());
        }
    }

    fn answer<'a>(&self, search: &mut (dyn Search<'a> + 'a), outcome: Outcome) -> Answer {
        let model = if outcome == Outcome::Satisfiable { search.model() } else { None };
        // no claim without the model
        let outcome = if outcome == Outcome::Satisfiable && model.is_none() {
            eprintln!("% a search answers satisfiable without a model (a bug)");
            Outcome::GaveUp
        } else {
            outcome
        };
        let statistics = search.statistics();
        let saved = outcome == Outcome::Proved && self.args.save_hints.is_some();
        let hints = if saved { search.hints() } else { Vec::new() };
        let r = search.refutation();
        let proof = (outcome == Outcome::Proved).then(|| r.proof());
        let answers = match &proof {
            Some(proof) if self.args.answers => Some(answers::find(r, self.problem, proof)),
            _ => None,
        };
        let statistics = self.statistics(statistics, r, proof.as_ref());
        Answer { outcome, proof, statistics, hints, model, answers }
    }

    /// The statistics of a search for -v: those of its procedure
    /// (`search`), of its refutation, and of its proof if it has one.
    fn statistics(&self, search: String, r: &Refutation, proof: Option<&Proof>) -> String {
        let mut statistics = format!(
            "% search: {search}\n\
             % stats: rounds {} instances {} core {} types {} atoms {} clauses {} terms {} checked {}\n\
             % time(ms): total {} sat {} certify {}\n\
             % inputs: kept {} of {}, levels {}, goals {}{}{}{}{}",
            r.stats.rounds,
            r.instances(),
            proof.map_or(0, |p| p.core.len()),
            r.st.types.len(),
            r.atoms(),
            r.clauses(),
            r.st.terms.len(),
            proof.map_or("-".into(), |p| p.checked.map_or("no".into(), |n| format!("yes({n})"))),
            self.start.elapsed().as_millis(),
            r.stats.sat_ms,
            r.stats.certify_ms,
            r.stats.kept,
            self.problem.inputs.len(),
            r.stats.levels,
            r.stats.goals,
            match self.problem.inputs.len() - self.problem.assumptions() {
                0 if r.st.per_occurrence && self.problem.sorts.is_none() => {
                    ", schemas of epsilon terms too large".to_string()
                }
                0 => String::new(),
                n => format!(", schemas of epsilon terms {n}"),
            },
            match self.problem.hints.len() {
                0 => String::new(),
                n => format!(", hints {n}"),
            },
            match r.stats.formulas {
                Some(c) => format!(", changed {} (fell back {}), links {}", c.changed, c.fallback, c.links),
                None => String::new(),
            },
            r.stats.order.as_ref().map_or(String::new(), |o| format!("\n% order: {o}")),
        );
        if let Some(proof) = proof {
            let assumed = r.inputs.iter().filter(|i| i.critical.is_none()).count();
            statistics += &format!("\n{}", figures(r.st, assumed, proof));
        }
        statistics
    }

    /// For -v: the strategy, which it is of the list, and how the list was
    /// run.
    fn how_run(&self, number: usize, strategy: &Strategy) -> String {
        let Args { strategies, cores, .. } = self.args;
        let s = if *cores > 1 { "s" } else { "" };
        let how = if self.timed() { "in turn" } else { "side by side" };
        format!("{strategy}, {} of {} run {how} on {cores} thread{s}", number + 1, strategies.len())
    }

    /// Prints the answer (of a strategy, with its store) and returns the
    /// exit code, unless someone else reports one.
    fn report(&self, winner: Option<(usize, &Strategy, &Store)>, answer: &Answer) -> Option<u8> {
        let mut out = std::io::stdout().lock();
        if answer.outcome != Outcome::Proved && PROVED.load(Ordering::SeqCst) {
            return None;
        }
        if REPORTED.swap(true, Ordering::SeqCst) {
            return None;
        }
        let status = match answer.outcome {
            Outcome::Proved if self.contradictory(answer) => "ContradictoryAxioms",
            Outcome::Proved if self.problem.has_conjecture() => "Theorem",
            Outcome::Proved => "Unsatisfiable",
            Outcome::Satisfiable if self.problem.has_conjecture() => "CounterSatisfiable",
            Outcome::Satisfiable => "Satisfiable",
            Outcome::GaveUp => "GaveUp",
            Outcome::Timeout => "Timeout",
            Outcome::MemoryOut => "MemoryOut",
        };
        println!("% SZS status {status} for {}", self.problem.name);
        if let (Some((_, _, st)), Some(answers)) = (winner, &answer.answers) {
            let printed =
                answers.as_ref().map_err(|e| *e).and_then(|t| answers::print(st, &self.problem.name, t));
            if let (Err(why), true) = (printed, self.args.verbose) {
                println!("% no answer: {why}");
            }
        }
        if let (Outcome::MemoryOut, Some(mb)) = (answer.outcome, self.args.memory_limit) {
            println!("% The memory of the process is over its limit, {mb} MB.");
        }
        if answer.outcome == Outcome::GaveUp {
            println!("% Every strategy stopped without an answer.");
            if self.args.verbose {
                for text in STOPS.lock().unwrap_or_else(|e| e.into_inner()).iter() {
                    println!("{text}");
                }
            }
        }
        if let Some(model) = &answer.model {
            println!("{}", model.claim(self.problem.has_conjecture()));
        }
        if let (Some((_, _, st)), Some(proof), true) = (winner, &answer.proof, self.args.proof) {
            let problem = self.problem.with(&proof.defined);
            proof::print(st, problem.as_ref().unwrap_or(self.problem), proof, self.args.proof_graph);
        }
        if let (Some((_, _, st)), Some(model), true) = (winner, &answer.model, self.args.proof) {
            proof::print_model(st, self.problem, model.structure());
        }
        if let (Some((_, strategy, st)), Some(file), Outcome::Proved) =
            (winner, &self.args.save_hints, answer.outcome)
        {
            let head =
                format!("% the clauses derived by {strategy} for its proof of {}\n", self.problem.name);
            if let Err(e) = std::fs::write(file, head + &hints_file(st, &answer.hints)) {
                eprintln!("epic: --save-hints {}: {e}", file.display());
            }
        }
        if let (Some((k, strategy, _)), true) = (winner, self.args.verbose) {
            println!("% strategy: {}", self.how_run(k, strategy));
            println!("{}", answer.statistics);
        }
        let _ = out.flush();
        Some(if matches!(answer.outcome, Outcome::Proved | Outcome::Satisfiable) { 0 } else { 1 })
    }

    /// With `--cax`, in a problem with a conjecture: does the proof refute
    /// the axioms alone? Its check encodes only the inputs it uses, so a
    /// checked proof without the conjecture's input shows that the axioms
    /// are contradictory (the definitions of lambda terms made in the
    /// search, after the inputs of the problem, are axioms).
    fn contradictory(&self, answer: &Answer) -> bool {
        let Some(proof) = &answer.proof else { return false };
        let axiom = |i: &usize| self.problem.inputs.get(*i).is_none_or(|x| x.role == Role::Axiom);
        self.args.cax
            && self.problem.has_conjecture()
            && proof.checked.is_some()
            && proof.inputs.iter().all(axiom)
    }
}

/// The figures of a proof, for -v: the input formulas it uses of the
/// `inputs`; its critical formulas, of those generated, and their epsilon
/// types; the largest of their witnesses, as a tree; the deepest nesting
/// of epsilon symbols in their epsilon terms and witnesses; its equality
/// lemmas; and the clauses and lemmas of the check by reverse unit
/// propagation (`-` if it was not checked).
fn figures(st: &Store, inputs: usize, proof: &Proof) -> String {
    let core = &proof.core;
    let types: FxHashSet<u32> = core.iter().filter_map(|&(e, _, _)| st.eps_type(e)).collect();
    let witness = core.iter().map(|&(_, t, _)| st.terms[t as usize].size).max().unwrap_or(0);
    let depth = core.iter().flat_map(|&(e, t, _)| [e, t]).map(|x| st.terms[x as usize].eps_depth).max();
    format!(
        "% proof: inputs {} of {inputs}, critical formulas {} of {} in {} types, largest witness {witness}, \
         epsilon depth {}, lemmas {}, clauses {}, rup lemmas {}",
        proof.inputs.len(),
        core.len(),
        proof.generated,
        types.len(),
        depth.unwrap_or(0),
        proof.lemmas.len(),
        proof.clauses,
        proof.checked.map_or("-".to_string(), |n| n.to_string()),
    )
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

/// The order of a schedule: the strategies of the list, one after the
/// other; with `--repeat`, once all of them have stopped, again those that
/// used all their time, with twice the time of the round before.
pub struct Turns<'a> {
    list: &'a [Strategy],
    repeat: bool,
    state: Mutex<TurnState>,
    changed: Condvar,
}

struct TurnState {
    round: u32,
    /// The next strategy of the round.
    next: usize,
    /// Those started and not yet stopped.
    running: usize,
    /// Those that may run again: they have a time, and have used it all.
    again: Vec<bool>,
}

/// What a schedule has to run now.
pub enum Turn {
    /// The number of a strategy in the list, and the strategy with its
    /// time in this round.
    Run(usize, Box<Strategy>),
    /// Nothing until a running strategy stops.
    Wait,
    End,
}

impl<'a> Turns<'a> {
    pub fn new(list: &'a [Strategy], repeat: bool) -> Self {
        let again = list.iter().map(|s| s.time().is_some()).collect();
        let state = TurnState { round: 0, next: 0, running: 0, again };
        Turns { list, repeat, state: Mutex::new(state), changed: Condvar::new() }
    }

    /// The next turn, without waiting.
    pub fn turn(&self) -> Turn {
        self.take(&mut self.state.lock().unwrap())
    }

    /// The next strategy to run, once there is one; `None` at the end.
    fn wait(&self) -> Option<(usize, Strategy)> {
        let mut s = self.state.lock().unwrap();
        loop {
            match self.take(&mut s) {
                Turn::Run(k, strategy) => return Some((k, *strategy)),
                Turn::Wait => s = self.changed.wait(s).unwrap(),
                Turn::End => return None,
            }
        }
    }

    fn take(&self, s: &mut TurnState) -> Turn {
        loop {
            if let Some(k) = (s.next..self.list.len()).find(|&k| s.round == 0 || s.again[k]) {
                s.next = k + 1;
                s.running += 1;
                let strategy = &self.list[k];
                let twice = 1u32.checked_shl(s.round).unwrap_or(u32::MAX);
                let strategy = match strategy.time() {
                    Some(t) if s.round > 0 => strategy.with_time(Some(t.saturating_mul(twice))),
                    _ => strategy.clone(),
                };
                return Turn::Run(k, Box::new(strategy));
            }
            s.next = self.list.len();
            if s.running > 0 {
                return Turn::Wait;
            }
            if !self.repeat || !s.again.contains(&true) {
                return Turn::End;
            }
            s.round += 1;
            s.next = 0;
        }
    }

    /// Strategy `k` has stopped; `again` if it used all its time, so that
    /// more time could help.
    pub fn stopped(&self, k: usize, again: bool) {
        let mut s = self.state.lock().unwrap();
        s.running -= 1;
        s.again[k] &= again;
        drop(s);
        self.changed.notify_all();
    }
}
