//! epic: a SAT-based theorem prover for the epsilon calculus.
//!
//! The input (TPTP FOF/CNF, possibly with epsilon terms `@+[X] : phi`) is
//! translated into closed quantifier-free epsilon formulas. The prover then
//! searches for critical instances `A(t) => A(eps x. A)` that make the
//! refutation set propositionally unsatisfiable.

mod check;
mod cnf;
mod index;
mod search;
mod store;
mod tptp;
mod translate;

use rustc_hash::FxHashSet;
use std::path::{Path, PathBuf};
use std::io::Write;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use search::{Options, Outcome, Proof, Search, Step};
use store::{FId, FNode, Store, TermId};

struct Args {
    file: PathBuf,
    time: f64,
    batch: usize,
    certify: bool,
    proof: bool,
    verbose: bool,
    root: Option<PathBuf>,
    max_weight: u32,
    trace: bool,
    age_ratio: usize,
    /// One strategy per entry: does it expand literals cheapest first?
    queues: Vec<bool>,
}

fn usage() -> ! {
    eprintln!(
        "usage: epic [options] FILE\n\
         \x20 -t, --time SECONDS    time limit (default 300, 0 = none)\n\
         \x20 --batch N             most instances added between two SAT calls (default 2048)\n\
         \x20 --age-ratio N         cheapest candidates taken per oldest one (default 1)\n\
         \x20 --max-weight N        largest witness term considered (default 400)\n\
         \x20 --queue LIST          order in which new literals are expanded: fifo, cost, or\n\
         \x20                       both as fifo,cost to run the two side by side (default)\n\
         \x20 --tptp-root DIR       where include() files are looked up (also $TPTP)\n\
         \x20 --no-certify          do not re-check the propositional refutation\n\
         \x20 --no-proof            do not print the proof\n\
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
        verbose: false,
        root: None,
        max_weight: 400,
        trace: false,
        age_ratio: 1,
        queues: vec![false, true],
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
            "-v" | "--verbose" => a.verbose = true,
            "--trace" => a.trace = true,
            "--age-ratio" => a.age_ratio = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--queue" => {
                a.queues = val(&mut i)
                    .split(',')
                    .map(|q| match q {
                        "fifo" => false,
                        "cost" => true,
                        _ => usage(),
                    })
                    .collect()
            }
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

/// Epsilon types mentioned by the given formulas, closed under nesting.
fn used_types(st: &Store, roots: &[FId]) -> Vec<u32> {
    fn term(st: &Store, t: TermId, seen: &mut FxHashSet<TermId>, types: &mut FxHashSet<u32>, todo: &mut Vec<FId>) {
        if !seen.insert(t) {
            return;
        }
        if let Some(k) = st.eps_type(t) {
            if types.insert(k) {
                todo.push(st.types[k as usize].body);
            }
        }
        for &a in st.args(t) {
            term(st, a, seen, types, todo);
        }
    }
    let mut types = FxHashSet::default();
    let mut seen_t = FxHashSet::default();
    let mut seen_f = FxHashSet::default();
    let mut todo: Vec<FId> = roots.to_vec();
    while let Some(f) = todo.pop() {
        if !seen_f.insert(f) {
            continue;
        }
        match &st.forms[f as usize] {
            FNode::True | FNode::False => {}
            FNode::Atom(a) => {
                for &t in st.atoms[*a as usize].args.iter() {
                    term(st, t, &mut seen_t, &mut types, &mut todo);
                }
            }
            FNode::Not(a) => todo.push(*a),
            FNode::And(xs) | FNode::Or(xs) => todo.extend(xs.iter().copied()),
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                todo.push(*a);
                todo.push(*b);
            }
        }
    }
    let mut v: Vec<u32> = types.into_iter().collect();
    v.sort_unstable();
    v
}

fn print_proof(st: &Store, name: &str, inputs: &[translate::Input], proof: &Proof) {
    let mut roots: Vec<FId> = inputs.iter().map(|i| i.form).collect();
    roots.extend(proof.core.iter().map(|c| c.2));
    println!("% SZS output start Proof for {}", name);
    println!("% Epsilon types (X0 is bound, X1..Xn are parameters):");
    for k in used_types(st, &roots) {
        println!("%   {}", st.show_type(k));
    }
    println!("% Translated refutation set:");
    for i in inputs {
        let role = match i.role {
            tptp::Role::Axiom => "axiom",
            tptp::Role::NegatedConjecture => "negated_conjecture",
            tptp::Role::Conjecture => "negated_conjecture", // the conjecture, negated
        };
        println!("input({}, {}, {}).", i.name, role, st.show_form(i.form));
    }
    println!("% Critical instances A(t) => A(eps x. A), {} of {} generated:", proof.core.len(), proof.total_instances);
    for (n, &(e, t, f)) in proof.core.iter().enumerate() {
        println!("critical(c{}, eps({}), witness({}), {}).", n + 1, st.show_term(e), st.show_term(t), st.show_form(f));
    }
    match proof.checked {
        Some(l) => println!(
            "% Propositional refutation: {} clauses, checked by reverse unit propagation ({} lemmas).",
            proof.clauses, l
        ),
        None => println!("% Propositional refutation: reported by the SAT solver, not independently checked."),
    }
    println!("% SZS output end Proof for {}", name);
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
    let args = parse_args();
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
    let mut st = Store::new();
    let (inputs, has_conjecture) = match translate::translate(&mut st, &loader.statements) {
        Ok(x) => x,
        Err(e) => {
            println!("% SZS status Inappropriate for {}", name);
            println!("% {}", e);
            return ExitCode::from(3);
        }
    };
    let translate_ms = start.elapsed().as_millis();

    // the strategies run side by side, each with its own copy of the
    // store; the one that has used the least time takes the next round
    let strategies: Vec<Options> = args
        .queues
        .iter()
        .map(|&cost_queue| Options {
            batch: args.batch,
            deadline,
            certify: args.certify,
            max_weight: args.max_weight,
            trace: args.trace,
            age_ratio: args.age_ratio,
            cost_queue,
        })
        .collect();
    let mut stores = vec![st];
    while stores.len() < strategies.len() {
        let copy = stores[0].clone();
        stores.push(copy);
    }
    let (winner, outcome, proof, stats, natoms, nclauses, pool) = {
        let mut searches: Vec<Search> =
            stores.iter_mut().zip(&strategies).map(|(st, opts)| Search::new(st, &inputs, opts)).collect();
        for s in searches.iter_mut() {
            s.start();
        }
        let mut used = vec![Duration::ZERO; searches.len()];
        let (w, outcome) = loop {
            let i = (0..searches.len()).min_by_key(|&i| used[i]).unwrap();
            let t = Instant::now();
            let r = searches[i].step();
            used[i] += t.elapsed();
            if let Step::Done(o) = r {
                break (i, o);
            }
        };
        let proof = if outcome == Outcome::Proved { Some(searches[w].proof()) } else { None };
        let s = &mut searches[w];
        (w, outcome, proof, std::mem::take(&mut s.stats), s.natoms(), s.nclauses(), s.pool_size())
    };
    let st = &stores[winner];

    // from here on the result is ours to print
    let _lock = std::io::stdout().lock();
    if DONE.swap(true, Ordering::SeqCst) {
        return ExitCode::from(1);
    }
    match outcome {
        Outcome::Proved => {
            println!("% SZS status {} for {}", if has_conjecture { "Theorem" } else { "Unsatisfiable" }, name);
            if args.proof {
                print_proof(&st, &name, &inputs, proof.as_ref().unwrap());
            }
        }
        Outcome::Saturated => {
            println!("% SZS status GaveUp for {}", name);
            println!("% No conflict left for the propositional model: no critical instance found.");
        }
        Outcome::Timeout => println!("% SZS status Timeout for {}", name),
    }
    if args.verbose {
        let p = proof.as_ref();
        println!(
            "% strategy: {} queue, {} of {} run side by side",
            if args.queues[winner] { "cost" } else { "fifo" },
            winner + 1,
            args.queues.len()
        );
        println!(
            "% stats: rounds {} instances {} core {} schemas {} insts {} types {} atoms {} clauses {} terms {}",
            stats.rounds,
            stats.instances,
            p.map_or(0, |p| p.core.len()),
            stats.schemas,
            stats.insts,
            st.types.len(),
            natoms,
            nclauses,
            st.terms.len()
        );
        println!(
            "% stats: conflicts {} scanned {} specialized {} pool {} unifications {} checked {}",
            stats.conflicts,
            stats.scanned,
            stats.specialized,
            pool,
            stats.unifications,
            p.map_or("-".to_string(), |p| p.checked.map_or("no".into(), |l| format!("yes({})", l)))
        );
        println!(
            "% time(ms): total {} translate {} sat {} select {} (variants {} literals {} conflicts {}) add {} certify {}",
            start.elapsed().as_millis(),
            translate_ms,
            stats.sat_ms,
            stats.select_ms,
            stats.variant_ms,
            stats.lit_ms,
            stats.unify_ms,
            stats.add_ms,
            stats.certify_ms
        );
    }
    if args.verbose {
        println!(
            "% time(ms) adding: critical {} encode {} register {} variants {} schemas {}",
            stats.t_crit / 1_000_000,
            stats.t_enc / 1_000_000,
            stats.t_flush / 1_000_000,
            stats.t_build / 1_000_000,
            stats.t_schema / 1_000_000
        );
    }
    if outcome == Outcome::Proved {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
