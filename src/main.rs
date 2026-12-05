//! epic: a SAT-based theorem prover for the epsilon calculus.
//!
//! The input (TPTP FOF/CNF, possibly with epsilon terms `@+[X] : phi`) is
//! translated into closed quantifier-free epsilon formulas. The prover then
//! searches for critical instances `A(t) => A(eps x. A)` that make the
//! refutation set propositionally unsatisfiable.

mod check;
mod cnf;
mod index;
mod dtree;
mod proof;
mod resolution;
mod ground;
mod rawsat;
mod search;
mod store;
mod tptp;
mod translate;
mod unify;

use std::path::{Path, PathBuf};
use std::io::Write;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use search::{Options, Outcome, Proof, ProofForm, Search, Step};
use store::Store;

struct Args {
    file: PathBuf,
    time: f64,
    batch: usize,
    certify: bool,
    proof: bool,
    /// The form of the proof of a resolution refutation.
    proof_form: ProofForm,
    verbose: bool,
    root: Option<PathBuf>,
    max_weight: u32,
    trace: bool,
    age_ratio: usize,
    /// The strategies run side by side.
    strategies: Vec<Strategy>,
    /// Relative share of the time of each strategy (default: equal).
    shares: Vec<f64>,
    /// Threads; strategy k runs on thread k mod cores.
    cores: usize,
    res_max_weight: u32,
    /// Lemmas learned from conflicts: their most atom occurrences.
    learn: usize,
    lemma_lits: usize,
    lemma_terms: bool,
    mix_hints: u64,
    /// Only print the problem back, includes expanded and fully parenthesized.
    print_tptp: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Strategy {
    /// Inst-Gen, literals expanded in the order they were selected
    Fifo,
    /// Inst-Gen, literals expanded cheapest first
    Cost,
    /// resolution finds the critical instances: positive resolution
    Res,
    /// the same with set-of-support resolution, from the goal
    Sos,
    /// Inst-Gen and positive resolution together: the model meets the
    /// unit clauses that resolution derives
    Mix,
    /// Inst-Gen on the clauses themselves, for function-free problems (EPR)
    Epr,
}

impl Strategy {
    fn name(self) -> &'static str {
        match self {
            Strategy::Fifo => "fifo",
            Strategy::Cost => "cost",
            Strategy::Res => "res",
            Strategy::Sos => "sos",
            Strategy::Mix => "mix",
            Strategy::Epr => "epr",
        }
    }
}

fn usage() -> ! {
    eprintln!(
        "usage: epic [options] FILE\n\
         \x20 -t, --time SECONDS    time limit (default 300, 0 = none)\n\
         \x20 --batch N             most instances added between two SAT calls (default 2048)\n\
         \x20 --age-ratio N         cheapest candidates taken per oldest one (default 1)\n\
         \x20 --max-weight N        largest witness term considered (default 400)\n\
         \x20 --strategies LIST     strategies run side by side, among fifo, cost, res,\n\
         \x20                       sos, mix and epr (default mix,sos,res, then cost\n\
         \x20                       and fifo when there are cores to spare: one per\n\
         \x20                       core, at most 5; epr first on function-free\n\
         \x20                       problems, where it can also answer Satisfiable)\n\
         \x20 --shares LIST         relative time of each strategy, as 2,1,1,1 (default\n\
         \x20                       equal, but 3 for epr in the default portfolio)\n\
         \x20 --cores N             threads; strategy k runs on thread k mod N and the\n\
         \x20                       strategies of a thread share it (default: one per\n\
         \x20                       strategy, at most the cores available)\n\
         \x20 --learn N             fifo, cost, mix: learn lemmas from conflicts, the\n\
         \x20                       resolvent of the two instances, of at most N atom\n\
         \x20                       occurrences (default 0: none)\n\
         \x20 --res-max-weight N    heaviest clause kept by res and sos (default 100)\n\
         \x20 --lemma-lits N        mix: longest derived clause used as a lemma (default 1)\n\
         \x20 --lemma-terms         mix: a lemma gets epsilon terms of its own, and an\n\
         \x20                       instance of it costs one chain of critical\n\
         \x20                       formulas from them (default: the expansion of its\n\
         \x20                       derivation down to the input formulas)\n\
         \x20 --mix-hints N         mix: one given clause in N is one the SAT model\n\
         \x20                       makes false (default 0: none)\n\
         \x20 --print-tptp          print the problem, includes expanded and fully\n\
         \x20                       parenthesized, and stop\n\
         \x20 --tptp-root DIR       where include() files are looked up (also $TPTP)\n\
         \x20 --no-certify          do not re-check the propositional refutation\n\
         \x20 --no-proof            do not print the proof\n\
         \x20 --proof-form F        the form of a proof that comes from resolution\n\
         \x20                       (res, sos, mix): flat (default), one propositional\n\
         \x20                       step from the input formulas and the critical\n\
         \x20                       instances; lemmas, one step per derived clause,\n\
         \x20                       at epsilon terms of its own; compact, steps only\n\
         \x20                       for the derived clauses where a step costs less\n\
         \x20                       than expanding the clause at each of its uses\n\
         \x20 -v, --verbose         print statistics\n\
         \x20 --trace               print every critical instance as it is added (stderr)"
    );
    std::process::exit(2)
}

fn parse_args() -> Args {
    let mut a = Args {
        file: PathBuf::new(),
        time: 300.0,
        batch: 2048,
        certify: true,
        proof: true,
        proof_form: ProofForm::Flat,
        verbose: false,
        root: None,
        max_weight: 400,
        trace: false,
        age_ratio: 1,
        strategies: Vec::new(),
        shares: Vec::new(),
        cores: 0,
        res_max_weight: 100,
        learn: 0,
        lemma_lits: 1,
        lemma_terms: false,
        mix_hints: 0,
        print_tptp: false,
    };
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let mut file = None;
    let mut i = 0;
    let val = |i: &mut usize| -> String {
        *i += 1;
        argv.get(*i).cloned().unwrap_or_else(|| usage())
    };
    while i < argv.len() {
        match argv[i].as_str() {
            "-t" | "--time" => a.time = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--batch" => a.batch = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--max-weight" => a.max_weight = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--tptp-root" => a.root = Some(PathBuf::from(val(&mut i))),
            "--no-certify" => a.certify = false,
            "--no-proof" => a.proof = false,
            "--proof-form" => {
                a.proof_form = match val(&mut i).as_str() {
                    "flat" => ProofForm::Flat,
                    "lemmas" => ProofForm::Lemmas,
                    "compact" => ProofForm::Compact,
                    _ => usage(),
                }
            }
            "-v" | "--verbose" => a.verbose = true,
            "--trace" => a.trace = true,
            "--age-ratio" => a.age_ratio = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--strategies" => {
                a.strategies = val(&mut i)
                    .split(',')
                    .map(|q| match q {
                        "fifo" => Strategy::Fifo,
                        "cost" => Strategy::Cost,
                        "res" => Strategy::Res,
                        "sos" => Strategy::Sos,
                        "mix" => Strategy::Mix,
                        "epr" => Strategy::Epr,
                        _ => usage(),
                    })
                    .collect()
            }
            "--shares" => {
                a.shares = val(&mut i).split(',').map(|x| x.parse().unwrap_or_else(|_| usage())).collect();
            }
            "--cores" => a.cores = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--print-tptp" => a.print_tptp = true,
            "--res-max-weight" => a.res_max_weight = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--learn" => a.learn = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--lemma-lits" => a.lemma_lits = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--lemma-terms" => a.lemma_terms = true,
            "--mix-hints" => a.mix_hints = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "-h" | "--help" => usage(),
            s if s.starts_with('-') => {
                eprintln!("unknown option {}", s);
                usage()
            }
            s => file = Some(PathBuf::from(s)),
        }
        i += 1;
    }
    a.file = file.unwrap_or_else(|| usage());
    a.batch = a.batch.max(1);
    a
}

/// The default strategies (when `--strategies` is not given) and the
/// threads, once it is known whether the problem is function-free.
fn portfolio(a: &mut Args, flat: bool) {
    // the default portfolio, in order of the problems each adds (TPTP, 5 s,
    // each strategy alone: mix 2277, then sos +102, res +56, cost +7, fifo
    // +2): the first three always, the other two on cores to spare; on
    // function-free problems epr as well, first
    let avail = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    if a.strategies.is_empty() {
        const PORTFOLIO: [Strategy; 5] = [Strategy::Mix, Strategy::Sos, Strategy::Res, Strategy::Cost, Strategy::Fifo];
        let n = if a.cores > 0 { a.cores } else { avail }.clamp(3, PORTFOLIO.len());
        if flat {
            a.strategies.push(Strategy::Epr);
            // on a thread it shares, epr gets 3 times the time of each other
            // strategy (one core, epr,mix,sos,res with shares 1, 3, 9:
            // CNF_UNS_EPR_NEQ 423, 429, 423 of 535 at 5 s; CASC-30 EPU 24,
            // 27, 28 of 100 at 30 s; epr alone 406 and 34)
            if a.shares.is_empty() {
                a.shares = vec![3.0];
            }
        }
        a.strategies.extend_from_slice(&PORTFOLIO[..n]);
    }
    if a.cores == 0 {
        a.cores = avail.min(a.strategies.len());
    }
}

/// Is the clausified problem function-free (as `epr` wants)? On a copy of
/// the store, which the clausification fills.
fn flat_problem(st: &Store, statements: &[tptp::Statement]) -> bool {
    let mut st = st.clone();
    match translate::lift(&mut st, statements) {
        Ok(lifted) => {
            let clauses = resolution::clausify(&mut st, &lifted);
            ground::flat(&st, &clauses)
        }
        Err(_) => false,
    }
}

/// Set once a final status is being printed.
static DONE: AtomicBool = AtomicBool::new(false);

/// Ends the process at the hard time limit, whatever it is doing. The
/// search stops by itself a little earlier; this is the safety net.
fn watchdog(name: String, limit: Duration) {
    std::thread::spawn(move || {
        std::thread::sleep(limit);
        let mut out = std::io::stdout().lock();
        if !DONE.swap(true, Ordering::SeqCst) {
            let _ = writeln!(out, "% SZS status Timeout for {}", name);
            let _ = out.flush();
            std::process::exit(1);
        }
    });
}

fn main() -> ExitCode {
    let mut args = parse_args();
    let start = Instant::now();
    let name = args.file.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_else(|| "problem".into());
    // the search aims to stop at 95% of the limit; the watchdog enforces it
    let deadline = if args.time > 0.0 { Some(start + Duration::from_secs_f64(args.time * 0.95)) } else { None };
    if args.time > 0.0 {
        watchdog(name.clone(), Duration::from_secs_f64(args.time));
    }

    let mut loader = tptp::Loader::new(args.root.clone());
    if let Err(e) = loader.load(Path::new(&args.file), None) {
        let status = if e.contains("not supported") || e.contains("unsupported") { "Inappropriate" } else { "SyntaxError" };
        println!("% SZS status {} for {}", status, name);
        println!("% {}", e);
        return ExitCode::from(3);
    }
    if args.print_tptp {
        for s in &loader.statements {
            println!("{}", tptp::show_statement(s));
        }
        return ExitCode::SUCCESS;
    }
    // equality is an ordinary predicate with its axioms (not in --print-tptp,
    // which prints the problem as given)
    let uses_eq = tptp::uses_equality(&loader.statements);
    // numbers are interpreted in TPTP (1 != 2), not here: no Satisfiable
    // answer when they meet equality
    let numbers = uses_eq && tptp::has_numbers(&loader.statements);
    if uses_eq {
        let ax = tptp::equality_axioms(&loader.statements);
        loader.statements.extend(ax);
    }
    let mut st = Store::new();
    let (inputs, has_conjecture) = match translate::translate(&mut st, &loader.statements) {
        Ok(x) => x,
        Err(e) => {
            println!("% SZS status Inappropriate for {}", name);
            println!("% {}", e);
            return ExitCode::from(3);
        }
    };
    let sat_answer = !st.per_occurrence && !numbers;
    let flat = args.strategies.is_empty() && flat_problem(&st, &loader.statements);
    portfolio(&mut args, flat);
    let args = args;
    let translate_ms = start.elapsed().as_millis();

    // every strategy works on its own copy of the store
    let opts: Vec<Options> = args
        .strategies
        .iter()
        .map(|&s| Options {
            batch: args.batch,
            deadline,
            certify: args.certify,
            max_weight: args.max_weight,
            trace: args.trace,
            age_ratio: args.age_ratio,
            cost_queue: s == Strategy::Cost,
            learn: args.learn,
            resolution: s == Strategy::Res || s == Strategy::Sos || s == Strategy::Mix,
            mix: s == Strategy::Mix,
            res_sos: s == Strategy::Sos,
            res_max_weight: args.res_max_weight,
            lemma_lits: args.lemma_lits,
            lemma_terms: args.lemma_terms,
            mix_hints: args.mix_hints,
            ground: s == Strategy::Epr,
            proof_form: args.proof_form,
            sat_answer,
        })
        .collect();
    let mut stores = vec![st];
    while stores.len() < opts.len() {
        let copy = stores[0].clone();
        stores.push(copy);
    }
    // the resolution strategies clausify their own copy of the input
    let mut lifted: Vec<Option<Vec<translate::Lifted>>> = Vec::new();
    for (k, st) in stores.iter_mut().enumerate() {
        lifted.push(if opts[k].resolution || opts[k].ground { translate::lift(st, &loader.statements).ok() } else { None });
    }
    let ctx = Ctx {
        args: &args,
        name: &name,
        statements: &loader.statements,
        inputs: &inputs,
        opts: &opts,
        has_conjecture,
        start,
        translate_ms,
    };

    // strategy k runs on thread k mod cores
    let cores = args.cores.clamp(1, opts.len());
    let mut groups: Vec<Group> = (0..cores).map(|_| (Vec::new(), Vec::new(), Vec::new())).collect();
    for (k, (st, l)) in stores.iter_mut().zip(lifted).enumerate() {
        let g = &mut groups[k % cores];
        g.0.push(k);
        g.1.push(st);
        g.2.push(l);
    }
    let code = if cores == 1 {
        let (members, mut refs, lifted) = groups.pop().unwrap();
        run_group(&ctx, &members, &mut refs, lifted)
    } else {
        std::thread::scope(|sc| {
            for (members, mut refs, lifted) in groups {
                let ctx = &ctx;
                sc.spawn(move || {
                    // the first thread with an answer prints it and ends the process
                    if let Some(code) = run_group(ctx, &members, &mut refs, lifted) {
                        std::process::exit(code as i32);
                    }
                });
            }
        });
        None
    };
    match code {
        Some(c) => ExitCode::from(c),
        // every strategy stopped without an answer
        None => ExitCode::from(report(&ctx, 0, &stores[0], Finish::stopped()).unwrap_or(1)),
    }
}

/// The strategies of one thread: their numbers, stores and lifted inputs.
type Group<'a> = (Vec<usize>, Vec<&'a mut Store>, Vec<Option<Vec<translate::Lifted>>>);

/// What all the strategies share.
struct Ctx<'a> {
    args: &'a Args,
    name: &'a str,
    statements: &'a [tptp::Statement],
    inputs: &'a [translate::Input],
    opts: &'a [Options],
    has_conjecture: bool,
    start: Instant,
    translate_ms: u128,
}

/// The state of the strategy that ended the run.
struct Finish {
    outcome: Outcome,
    proof: Option<Proof>,
    stats: search::Stats,
    natoms: usize,
    nclauses: usize,
    pool: usize,
    res_stats: Option<String>,
}

impl Finish {
    fn of(s: &mut Search, outcome: Outcome, res_stats: Option<String>) -> Finish {
        let proof = if outcome == Outcome::Proved { Some(s.proof()) } else { None };
        Finish {
            outcome,
            proof,
            stats: std::mem::take(&mut s.stats),
            natoms: s.natoms(),
            nclauses: s.nclauses(),
            pool: s.pool_size(),
            res_stats,
        }
    }

    fn stopped() -> Finish {
        Finish {
            outcome: Outcome::Saturated,
            proof: None,
            stats: Default::default(),
            natoms: 0,
            nclauses: 0,
            pool: 0,
            res_stats: None,
        }
    }
}

/// Runs a group of strategies on this thread, each on its own store: the
/// strategy furthest behind its share of the time takes the next step.
/// Prints the answer of the first one that ends and exits the process with
/// its code. None if every strategy stopped without an answer, or if
/// someone else (another thread, the watchdog) prints the answer.
fn run_group(
    ctx: &Ctx,
    members: &[usize],
    stores: &mut [&mut Store],
    mut lifted: Vec<Option<Vec<translate::Lifted>>>,
) -> Option<u8> {
    let share = |k: usize| ctx.args.shares.get(k).copied().filter(|&x| x > 0.0).unwrap_or(1.0);
    let code = {
        let mut searches: Vec<Search> =
            stores.iter_mut().zip(members).map(|(st, &k)| Search::new(&mut **st, ctx.inputs, &ctx.opts[k])).collect();
        let mut alive = vec![true; searches.len()];
        for (i, s) in searches.iter_mut().enumerate() {
            if ctx.opts[members[i]].resolution {
                alive[i] = match lifted[i].take() {
                    Some(l) => s.set_resolution(l),
                    None => false,
                };
            }
            if ctx.opts[members[i]].ground {
                alive[i] = match lifted[i].take() {
                    Some(l) => s.set_ground(l),
                    None => false,
                };
            }
            if alive[i] {
                s.start();
            }
        }
        let mut used = vec![Duration::ZERO; searches.len()];
        let (i, outcome) = loop {
            let Some(i) = (0..searches.len()).filter(|&i| alive[i]).min_by(|&i, &j| {
                (used[i].as_secs_f64() / share(members[i])).total_cmp(&(used[j].as_secs_f64() / share(members[j])))
            }) else {
                return None;
            };
            let t = Instant::now();
            let r = searches[i].step();
            used[i] += t.elapsed();
            match r {
                Step::Continue => {}
                Step::Done(o) => break (i, o),
                Step::Stopped => alive[i] = false,
            }
        };
        // the resolution statistics of the winner, else of the first
        // resolution strategy of the group
        let res_stats = searches[i]
            .res_stats()
            .map(|r| format!("{:?}", r))
            .or_else(|| searches[i].ground_stats())
            .or_else(|| searches.iter().find_map(|s| s.res_stats()).map(|r| format!("{:?}", r)));
        let fin = Finish::of(&mut searches[i], outcome, res_stats);
        // print first, then end the process at once: freeing the searches
        // (their indexes, clauses and solvers) can take longer than the
        // margin left before the time limit
        let code = report(ctx, members[i], searches[i].st, fin);
        if let Some(code) = code {
            std::process::exit(code as i32);
        }
        code
    };
    code
}

/// Prints the answer and returns the exit code, unless someone else
/// already prints one.
fn report(ctx: &Ctx, winner: usize, st: &Store, f: Finish) -> Option<u8> {
    let (args, name) = (ctx.args, ctx.name);
    let _lock = std::io::stdout().lock();
    if DONE.swap(true, Ordering::SeqCst) {
        return None;
    }
    match f.outcome {
        Outcome::Proved => {
            println!("% SZS status {} for {}", if ctx.has_conjecture { "Theorem" } else { "Unsatisfiable" }, name);
            if args.proof {
                proof::print(st, name, ctx.statements, ctx.inputs, f.proof.as_ref().unwrap());
            }
        }
        Outcome::Satisfiable => {
            println!("% SZS status {} for {}", if ctx.has_conjecture { "CounterSatisfiable" } else { "Satisfiable" }, name);
            println!("% Inst-Gen on the clauses (epr) is saturated: no selected literals conflict, so the clauses have a model.");
        }
        Outcome::Saturated => {
            println!("% SZS status GaveUp for {}", name);
            println!("% Every strategy stopped without an answer.");
        }
        Outcome::Timeout => println!("% SZS status Timeout for {}", name),
    }
    if args.verbose {
        let p = f.proof.as_ref();
        let stats = &f.stats;
        let cores = args.cores.clamp(1, args.strategies.len());
        println!(
            "% strategy: {}, {} of {} run side by side on {} thread{}",
            args.strategies[winner].name(),
            winner + 1,
            args.strategies.len(),
            cores,
            if cores > 1 { "s" } else { "" }
        );
        if let Some(r) = &f.res_stats {
            println!("% resolution: {}", r);
        }
        println!(
            "% stats: rounds {} instances {} core {} schemas {} insts {} types {} atoms {} clauses {} terms {}",
            stats.rounds,
            stats.instances,
            p.map_or(0, |p| p.core.len()),
            stats.schemas,
            stats.insts,
            st.types.len(),
            f.natoms,
            f.nclauses,
            st.terms.len()
        );
        if stats.lemmas > 0 || stats.res_ms > 0 || stats.res_work > 0 {
            println!(
                "% stats: refuted by resolution {} lemmas {} lemma instances {} lemma terms {} lemma critical {} in core {} resolution ms {} work resolution {} model {} visited {} satvars {}",
                if stats.res_refuted { "yes" } else { "no" }, stats.lemmas, stats.lemma_insts, stats.lemma_terms, stats.lemma_crit, stats.core_lemma, stats.res_ms, stats.res_work, stats.model_work, stats.visited, stats.sat_vars
            );
        }
        if stats.learned > 0 {
            println!("% stats: learned {} learned critical {} lemma critical in core {}", stats.learned, stats.learn_crit, stats.core_lemma);
        }
        println!(
            "% stats: conflicts {} scanned {} specialized {} pool {} unifications {} checked {}",
            stats.conflicts,
            stats.scanned,
            stats.specialized,
            f.pool,
            stats.unifications,
            p.map_or("-".to_string(), |p| p.checked.map_or("no".into(), |l| format!("yes({})", l)))
        );
        println!(
            "% time(ms): total {} translate {} sat {} select {} (variants {} literals {} conflicts {}) add {} certify {}",
            ctx.start.elapsed().as_millis(),
            ctx.translate_ms,
            stats.sat_ms,
            stats.select_ms,
            stats.variant_ms,
            stats.lit_ms,
            stats.unify_ms,
            stats.add_ms,
            stats.certify_ms
        );
        println!(
            "% time(ms) adding: critical {} encode {} register {} variants {} schemas {}",
            stats.t_crit / 1_000_000,
            stats.t_enc / 1_000_000,
            stats.t_flush / 1_000_000,
            stats.t_build / 1_000_000,
            stats.t_schema / 1_000_000
        );
    }
    let _ = std::io::stdout().flush();
    Some(if matches!(f.outcome, Outcome::Proved | Outcome::Satisfiable) { 0 } else { 1 })
}
