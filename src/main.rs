//! εpic: a theorem prover for first-order and higher-order logic, based on
//! the epsilon calculus.
//!
//! The input (TPTP FOF or CNF, or THF, which is first encoded in first-order
//! logic) is translated into closed quantifier-free formulas with epsilon
//! terms. The strategies then search for critical
//! formulas `A(t) => A(eps x. A)` that make it propositionally
//! unsatisfiable.

mod answers;
mod check;
mod clausify;
mod cli;
mod cnf;
#[cfg(test)]
mod documented;
mod eres;
mod euf;
mod features;
mod fmb;
mod formulas;
mod herbrand;
mod hol;
mod index;
mod instgen;
mod many;
mod model;
mod order;
mod problem;
mod processes;
mod proof;
mod prune;
mod queues;
mod raw;
mod refutation;
mod rewrite;
mod run;
mod schedule;
mod shuffle;
mod sine;
mod store;
mod strategy;
mod subsorts;
mod subsume;
mod tptp;
mod translate;
mod under;
mod unify;
mod unit;
mod unused;
mod weights;

use cli::{Args, Command};
use problem::{Problem, Rejected};
use refutation::Config;
use std::process::ExitCode;
use std::time::{Duration, Instant};
use store::Store;

fn main() -> ExitCode {
    match cli::parse(std::env::args().skip(1)) {
        Ok(Command::Help) => {
            print!("{}", cli::usage());
            ExitCode::SUCCESS
        }
        Ok(Command::Version) => {
            println!("epic {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Ok(Command::Run(args)) if args.files.len() > 1 => many::run(&args),
        // terms and formulas are walked recursively
        Ok(Command::Run(args)) => std::thread::Builder::new()
            .stack_size(run::STACK)
            .spawn(move || prove(*args))
            .expect("cannot start a thread")
            .join()
            .unwrap_or(ExitCode::from(101)),
        Err(message) => {
            eprintln!("epic: {message}\n\n{}", cli::usage());
            ExitCode::from(2)
        }
    }
}

fn prove(mut args: Args) -> ExitCode {
    let start = Instant::now();
    let file = args.files[0].clone();
    let name = many::name(&file);
    let limited = args.time > 0.0;
    if limited {
        run::watchdog(name.clone(), Duration::from_secs_f64(args.time));
    }
    let (mut statements, sorts) = match problem::load(&file, args.root.clone(), args.answers) {
        Ok(s) => s,
        Err(e) => return reject(&name, e),
    };
    if let Some(seed) = args.shuffle {
        shuffle::input(&mut statements, seed);
    }
    if args.print_tptp {
        for s in &statements {
            println!("{}", tptp::show_statement(s));
        }
        return ExitCode::SUCCESS;
    }
    if args.print_translation || args.print_clauses {
        let mut st = Store::new();
        st.def_weights = tptp::definition_weights(&statements, &|_, _| 1);
        let problem = match Problem::new(name.clone(), statements, sorts, &mut st) {
            Ok(problem) => problem,
            Err(e) => return reject(&name, e),
        };
        if args.print_translation {
            proof::print_translation(&mut st, &problem);
        }
        if args.print_clauses {
            return print_clauses(&mut st, &problem);
        }
        return ExitCode::SUCCESS;
    }
    let features = features::Features::new(&statements, sorts.is_some());
    let class = features.class();
    let rule = args.choose(&class).to_string();
    if args.verbose {
        println!("% features: {features}\n% schedule: rule {rule}");
    }
    if args.print_strategies {
        for s in &args.strategies {
            println!("{}", s.canonical());
        }
        return ExitCode::SUCCESS;
    }
    if args.strategies.is_empty() {
        println!("% SZS status GaveUp for {name}\n% no strategy for this problem");
        return ExitCode::from(1);
    }
    if args.processes {
        return processes::run(&args, &name, start).into();
    }
    let mut st = Store::new();
    st.def_weights = tptp::definition_weights(&statements, &|_, _| 1);
    let mut problem = match Problem::new(name.clone(), statements, sorts, &mut st) {
        Ok(p) => p,
        Err(e) => return reject(&name, e),
    };
    if let Some(file) = &args.hints {
        match problem::load_hints(file, args.root.clone()) {
            Ok(hints) => problem.hints = hints,
            Err(e) => {
                eprintln!("epic: --hints {}: {e}", file.display());
                return ExitCode::from(2);
            }
        }
    }
    // a proof is made and checked until 95% of the limit; the watchdog
    // enforces the limit
    let hard = limited.then(|| start + Duration::from_secs_f64(args.time * 0.95));
    // the search stops then too, or at the soft limit
    let soft = args.soft_time.map(|s| start + Duration::from_secs_f64(s));
    // a proof that needs no conjecture is looked for in a core
    let minimize = args.proof || args.cax;
    let check = Config { deadline: hard, certify: args.certify, minimize, trace: args.trace, cax: args.cax };
    let config = Config { deadline: soft.into_iter().chain(hard).min(), ..check.clone() };
    run::Run { args: &args, problem: &problem, config: &config, check: &check, start }.run(st).into()
}

/// Prints the clauses that eres starts from (`--print-clauses`), unless
/// they leave out more than the equality axioms, which TPTP's equality
/// makes true: they would then not be as satisfiable as the problem. For
/// a problem with epsilon terms of its own they are the clauses of its
/// formulas and of the schemas of these terms (`crate::raw`), which say
/// what the terms are; without schemas the clauses would not say it.
fn print_clauses(st: &mut Store, problem: &Problem) -> ExitCode {
    let refuse = |why: &str| {
        println!("% --print-clauses: not for this problem ({why})");
        ExitCode::from(1)
    };
    if problem.sorts.is_some() {
        return refuse("it is higher-order");
    }
    if st.per_occurrence && problem.assumptions() == problem.inputs.len() {
        return refuse("its epsilon terms have no schemas");
    }
    let Some(lifted) = problem.lift(st) else { return refuse("its formulas have no clausal form") };
    let using = problem.using(st, false, false, false, sine::Selection::default());
    // the bound on the tree: the clauses are written out as trees
    let set = eres::input_clause_set(st, &lifted, &using, 0, None, false);
    if set.dropped > 0 {
        return refuse("a clause is too large");
    }
    if set.refuted {
        return refuse("a formula is false by itself");
    }
    proof::print_clauses(st, problem, &set.clauses);
    ExitCode::SUCCESS
}

/// Reports a problem that cannot be read.
fn reject(name: &str, e: Rejected) -> ExitCode {
    println!("% SZS status {} for {name}\n% {}", e.status, e.message);
    ExitCode::from(3)
}
