//! epic: a SAT-based theorem prover for the epsilon calculus.
//!
//! The input (TPTP FOF/CNF, possibly with epsilon terms `@+[X] : phi`) is
//! translated into closed quantifier-free epsilon formulas. The prover then
//! searches for critical instances `A(t) => A(eps x. A)` that make the
//! refutation set propositionally unsatisfiable.

mod check;
mod cnf;
mod index;
mod order;
mod dtree;
mod pdtree;
mod proof;
mod resolution;
mod ground;
mod rawsat;
mod search;
mod store;
mod tptp;
mod translate;
mod unify;
mod unit;
mod eres;

use std::path::{Path, PathBuf};
use std::io::Write;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use search::{Options, Outcome, Proof, ProofForm, Search, Step};
use store::{Store, TermId};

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
    strategies: Vec<Spec>,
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
    /// Only print the clauses that `res` and `sos` start from.
    print_clauses: bool,
    /// Cut formulas, proved in turn before the problem (see `staged`).
    cuts: Option<PathBuf>,
    /// `unit`: heaviest fact kept, lightest facts taken per oldest one,
    /// negative facts derived too.
    unit_weight: u32,
    unit_ratio: usize,
    unit_neg: bool,
    unit_size: bool,
    /// `eres`: heaviest clause kept.
    eres_weight: u32,
}

/// The pure epsilon portfolio (`--strategies epsilon`): searches whose
/// objects are epsilon formulas and whose proofs are made as they go, no
/// clausal proof read back. Each `unit` setting proves condensed-detachment
/// problems that the others miss (TPTP, 10 s).
const EPSILON: [&str; 8] = ["fifo", "cost", "eres", "eres:nosel", "unit:w32:r8", "unit:neg", "unit:r16", "unit:v5"];

/// A strategy with its own settings, as `unit:neg:w48:r8` names it: they
/// override the global ones (`--unit-weight` ...) for this strategy only.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Spec {
    s: Strategy,
    /// `unit`, `eres`: heaviest fact or clause kept (`wN`).
    weight: Option<u32>,
    /// `unit`: lightest facts taken per oldest one (`rN`).
    ratio: Option<usize>,
    /// `unit`: most distinct variables in a fact kept (`vN`).
    vars: Option<u32>,
    /// `unit`: negative facts too (`neg`), facts by derivation size
    /// (`size`), subsumption only when a fact is picked (`lazy`).
    neg: bool,
    size: bool,
    lazy: bool,
    /// `eres`: no literal selection (`nosel`).
    nosel: bool,
}

impl Spec {
    fn plain(s: Strategy) -> Self {
        Spec { s, weight: None, ratio: None, vars: None, neg: false, size: false, lazy: false, nosel: false }
    }

    fn parse(q: &str) -> Option<Self> {
        let mut parts = q.split(':');
        let s = match parts.next()? {
            "fifo" => Strategy::Fifo,
            "cost" => Strategy::Cost,
            "res" => Strategy::Res,
            "sos" => Strategy::Sos,
            "mix" => Strategy::Mix,
            "epr" => Strategy::Epr,
            "unit" => Strategy::Unit,
            "eres" => Strategy::Eres,
            _ => return None,
        };
        let mut spec = Spec::plain(s);
        for p in parts {
            match p {
                "neg" if s == Strategy::Unit => spec.neg = true,
                "size" if s == Strategy::Unit => spec.size = true,
                "lazy" if s == Strategy::Unit => spec.lazy = true,
                "nosel" if s == Strategy::Eres => spec.nosel = true,
                _ if p.starts_with('w') && matches!(s, Strategy::Unit | Strategy::Eres) => {
                    spec.weight = Some(p[1..].parse().ok()?)
                }
                _ if p.starts_with('r') && s == Strategy::Unit => spec.ratio = Some(p[1..].parse().ok()?),
                _ if p.starts_with('v') && s == Strategy::Unit => spec.vars = Some(p[1..].parse().ok()?),
                _ => return None,
            }
        }
        Some(spec)
    }

    fn name(&self) -> String {
        let mut n = self.s.name().to_string();
        if self.neg {
            n.push_str(":neg");
        }
        if self.size {
            n.push_str(":size");
        }
        if self.lazy {
            n.push_str(":lazy");
        }
        if self.nosel {
            n.push_str(":nosel");
        }
        if let Some(w) = self.weight {
            n.push_str(&format!(":w{}", w));
        }
        if let Some(r) = self.ratio {
            n.push_str(&format!(":r{}", r));
        }
        if let Some(v) = self.vars {
            n.push_str(&format!(":v{}", v));
        }
        n
    }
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
    /// epsilon resolution, unit fragment: unit lemmas with epsilon terms of
    /// their own, each justified by critical formulas when it is made
    Unit,
    /// epsilon resolution: ordered resolution with selection on clauses
    /// with epsilon terms of their own
    Eres,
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
            Strategy::Unit => "unit",
            Strategy::Eres => "eres",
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
         \x20                       sos, mix, epr, unit and eres (default mix,sos,res, then cost\n\
         \x20                       and fifo when there are cores to spare: one per\n\
         \x20                       core, at most 5; epr first on function-free\n\
         \x20                       problems, where it can also answer Satisfiable);\n\
         \x20                       a strategy may carry settings of its own, which\n\
         \x20                       override the global ones: unit:neg:size:w48:r8\n\
         \x20                       (neg, size, wN, rN as --unit-neg, --unit-size,\n\
         \x20                       --unit-weight, --unit-ratio; vN: at most N\n\
         \x20                       distinct variables per fact; lazy: subsumption\n\
         \x20                       only when a fact is picked), eres:w500:nosel\n\
         \x20                       (nosel: no literal selection, ordered resolution\n\
         \x20                       alone); epsilon stands for the pure epsilon\n\
         \x20                       portfolio fifo,cost,eres,eres:nosel,unit:w32:r8,\n\
         \x20                       unit:neg,unit:r16,unit:v5\n\
         \x20 --shares LIST         relative time of each strategy, as 2,1,1,1 (default\n\
         \x20                       equal, but 3 for epr in the default portfolio)\n\
         \x20 --cores N             threads; strategy k runs on thread k mod N and the\n\
         \x20                       strategies of a thread share it (default: one per\n\
         \x20                       strategy, at most the cores available)\n\
         \x20 --learn N             fifo, cost, mix: learn lemmas from conflicts, the\n\
         \x20                       resolvent of the two instances, of at most N atom\n\
         \x20                       occurrences (default 0: none)\n\
         \x20 --cuts FILE           cut formulas (TPTP, in order, roles ignored): each\n\
         \x20                       is proved from the axioms and the cuts before it,\n\
         \x20                       then the problem from them all, each stage in its\n\
         \x20                       share of the time left; the critical instances of\n\
         \x20                       all the stages make one flat proof of the problem,\n\
         \x20                       in which the cuts no longer occur. A cut may name\n\
         \x20                       the cuts its stage uses, as the parents of an\n\
         \x20                       inference() annotation; the problem's stage then\n\
         \x20                       uses the cuts that no cut names\n\
         \x20 --res-max-weight N    heaviest clause kept by res and sos (default 100)\n\
         \x20 --lemma-lits N        mix: longest derived clause used as a lemma (default 1)\n\
         \x20 --lemma-terms         mix: a lemma gets epsilon terms of its own, and an\n\
         \x20                       instance of it costs one chain of critical\n\
         \x20                       formulas from them (default: the expansion of its\n\
         \x20                       derivation down to the input formulas)\n\
         \x20 --mix-hints N         mix: one given clause in N is one the SAT model\n\
         \x20                       makes false (default 0: none)\n\
         \x20 --unit-weight N       unit: heaviest fact kept (default 64)\n\
         \x20 --unit-ratio N        unit: lightest facts taken per oldest one (default 4)\n\
         \x20 --unit-neg            unit: derive negative facts too (default: only\n\
         \x20                       positive ones, as hyperresolution)\n\
         \x20 --unit-size           unit: take facts by derivation size, then weight\n\
         \x20                       (default: by weight)\n\
         \x20 --eres-weight N       eres: heaviest clause kept (default 1000)\n\
         \x20 --print-tptp          print the problem, includes expanded and fully\n\
         \x20                       parenthesized, and stop\n\
         \x20 --print-clauses       print the lifted clauses that res and sos start\n\
         \x20                       from, in TPTP (epsilon terms as function\n\
         \x20                       symbols), and stop\n\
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
        print_clauses: false,
        cuts: None,
        unit_weight: 64,
        unit_ratio: 4,
        unit_neg: false,
        unit_size: false,
        eres_weight: 1000,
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
                    .flat_map(|q| match q {
                        "epsilon" => EPSILON.iter().map(|q| Spec::parse(q).unwrap()).collect::<Vec<_>>(),
                        _ => vec![Spec::parse(q).unwrap_or_else(|| usage())],
                    })
                    .collect()
            }
            "--shares" => {
                a.shares = val(&mut i).split(',').map(|x| x.parse().unwrap_or_else(|_| usage())).collect();
            }
            "--cores" => a.cores = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--print-tptp" => a.print_tptp = true,
            "--print-clauses" => a.print_clauses = true,
            "--cuts" => a.cuts = Some(PathBuf::from(val(&mut i))),
            "--res-max-weight" => a.res_max_weight = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--learn" => a.learn = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--lemma-lits" => a.lemma_lits = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--lemma-terms" => a.lemma_terms = true,
            "--mix-hints" => a.mix_hints = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--unit-weight" => a.unit_weight = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--unit-ratio" => a.unit_ratio = val(&mut i).parse().unwrap_or_else(|_| usage()),
            "--unit-neg" => a.unit_neg = true,
            "--unit-size" => a.unit_size = true,
            "--eres-weight" => a.eres_weight = val(&mut i).parse().unwrap_or_else(|_| usage()),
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
            a.strategies.push(Spec::plain(Strategy::Epr));
            // on a thread it shares, epr gets 3 times the time of each other
            // strategy (one core, epr,mix,sos,res with shares 1, 3, 9:
            // CNF_UNS_EPR_NEQ 423, 429, 423 of 535 at 5 s; CASC-30 EPU 24,
            // 27, 28 of 100 at 30 s; epr alone 406 and 34)
            if a.shares.is_empty() {
                a.shares = vec![3.0];
            }
        }
        a.strategies.extend(PORTFOLIO[..n].iter().map(|&s| Spec::plain(s)));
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

/// Set once some strategy has a refutation (it is being certified): the
/// others then print no Timeout or GaveUp of their own.
static PROVING: AtomicBool = AtomicBool::new(false);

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
    // --cuts: the cut formulas, proved in turn before the problem (see `staged`)
    let cuts: Vec<tptp::Statement> = match &args.cuts {
        None => Vec::new(),
        Some(path) => {
            let mut l = tptp::Loader::new(args.root.clone());
            if let Err(e) = l.load(path, None) {
                println!("% SZS status SyntaxError for {}", name);
                println!("% {}: {}", path.display(), e);
                return ExitCode::from(3);
            }
            l.statements
        }
    };
    // equality is an ordinary predicate with its axioms (not in --print-tptp,
    // which prints the problem as given), for the symbols of the cuts too
    let uses_eq = tptp::uses_equality(&loader.statements) || tptp::uses_equality(&cuts);
    // numbers are interpreted in TPTP (1 != 2), not here: no Satisfiable
    // answer when they meet equality
    let numbers = uses_eq && tptp::has_numbers(&loader.statements);
    if uses_eq {
        let ax = if cuts.is_empty() {
            tptp::equality_axioms(&loader.statements)
        } else {
            let all: Vec<tptp::Statement> = loader.statements.iter().chain(&cuts).cloned().collect();
            tptp::equality_axioms(&all)
        };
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
    // the stages must identify epsilon terms alike (see `store`)
    if args.cuts.is_some() && (st.per_occurrence || cuts.iter().any(|c| translate::has_eps(&c.form))) {
        println!("% SZS status Inappropriate for {}", name);
        println!("% --cuts: not with epsilon terms in the input");
        return ExitCode::from(3);
    }
    if args.print_clauses {
        // the lifted clauses, in TPTP: epsilon terms are function symbols
        // (`epsK`), the definitions of the clausal form `epic_defN`
        let lifted = match translate::lift(&mut st, &loader.statements) {
            Ok(l) => l,
            Err(e) => {
                println!("% {}", e);
                return ExitCode::from(3);
            }
        };
        let clauses = resolution::clausify(&mut st, &lifted);
        for (i, c) in clauses.iter().enumerate() {
            let lits: Vec<String> =
                c.lits.iter().map(|&(a, s)| format!("{}{}", if s { "" } else { "~" }, st.show_atom(a).replace("$def", "epic_def"))).collect();
            let lits = if lits.is_empty() { vec!["$false".to_string()] } else { lits };
            println!("cnf(c{},{},({})).", i, if c.goal { "negated_conjecture" } else { "axiom" }, lits.join(" | "));
        }
        return ExitCode::SUCCESS;
    }
    let flat = args.strategies.is_empty() && flat_problem(&st, &loader.statements);
    portfolio(&mut args, flat);
    let args = args;
    let translate_ms = start.elapsed().as_millis();

    // every strategy works on its own copy of the store
    let opts: Vec<Options> = args.strategies.iter().map(|&s| options(&args, s, deadline, sat_answer)).collect();
    let ctx = Ctx {
        args: &args,
        name: &name,
        statements: &loader.statements,
        inputs: &inputs,
        opts: &opts,
        has_conjecture,
        start,
        translate_ms,
        stage: None,
        cut_note: None,
    };
    if args.cuts.is_some() {
        staged(&ctx, st, &cuts, deadline, sat_answer);
    }
    let mut stores = vec![st];
    while stores.len() < opts.len() {
        let copy = stores[0].clone();
        stores.push(copy);
    }
    let lifted = lift_all(&mut stores, &opts, &loader.statements);
    match run_all(&ctx, &mut stores, lifted) {
        Some(c) => ExitCode::from(c),
        // every strategy stopped without an answer
        None => ExitCode::from(report(&ctx, 0, &stores[0], Finish::stopped()).unwrap_or(1)),
    }
}

/// The options of strategy `s`, which stops at `deadline`.
fn options(args: &Args, spec: Spec, deadline: Option<Instant>, sat_answer: bool) -> Options {
    let s = spec.s;
    Options {
        batch: args.batch,
        deadline,
        certify: args.certify,
        core: args.proof,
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
        unit: s == Strategy::Unit,
        unit_weight: spec.weight.unwrap_or(args.unit_weight),
        unit_ratio: spec.ratio.unwrap_or(args.unit_ratio),
        unit_neg: spec.neg || args.unit_neg,
        unit_size: spec.size || args.unit_size,
        unit_lazy: spec.lazy,
        unit_vars: spec.vars.unwrap_or(u32::MAX),
        eres: s == Strategy::Eres,
        eres_weight: spec.weight.unwrap_or(args.eres_weight),
        eres_nosel: spec.nosel,
    }
}

/// The inputs of `statements` lifted for the strategies that clausify
/// them (resolution, `epr`), each in its own store.
fn lift_all(stores: &mut [Store], opts: &[Options], statements: &[tptp::Statement]) -> Vec<Option<Vec<translate::Lifted>>> {
    stores
        .iter_mut()
        .zip(opts)
        .map(|(st, o)| if o.resolution || o.ground || o.unit || o.eres { translate::lift(st, statements).ok() } else { None })
        .collect()
}

/// Runs the strategies, strategy k on its store `stores[k]` and on thread
/// k mod cores. As `run_group`: the exit code if this thread printed the
/// answer (with one thread; with several the thread that prints it ends
/// the process), else None.
fn run_all(ctx: &Ctx, stores: &mut [Store], lifted: Vec<Option<Vec<translate::Lifted>>>) -> Option<u8> {
    let cores = ctx.args.cores.clamp(1, ctx.opts.len());
    let mut groups: Vec<Group> = (0..cores).map(|_| (Vec::new(), Vec::new(), Vec::new())).collect();
    for (k, (st, l)) in stores.iter_mut().zip(lifted).enumerate() {
        let g = &mut groups[k % cores];
        g.0.push(k);
        g.1.push(st);
        g.2.push(l);
    }
    if cores == 1 {
        let (members, mut refs, lifted) = groups.pop().unwrap();
        run_group(ctx, &members, &mut refs, lifted)
    } else {
        std::thread::scope(|sc| {
            for (members, mut refs, lifted) in groups {
                sc.spawn(move || {
                    // the first thread with an answer prints it and ends the process
                    if let Some(code) = run_group(ctx, &members, &mut refs, lifted) {
                        std::process::exit(code as i32);
                    }
                });
            }
        });
        None
    }
}

/// `--cuts`: each cut in turn is proved from the axioms and the cuts proved
/// before it, then the problem from the axioms and all the cuts proved,
/// each stage in its share of the time left; a cut not proved is dropped.
/// A cut is the same propositional formula in every stage (the translation
/// is a function, and identical subformulas share their epsilon terms), so
/// what one stage proves is what the later ones assume, and the critical
/// instances of all the stages together refute the problem itself. They
/// make one flat proof of it, checked as any other, in which the cuts no
/// longer occur: in the epsilon calculus a cut on A is the tautology
/// A -> A, whose two copies of A share their epsilon terms, so a cut only
/// brings in its terms (Baaz and Lolić). Every stage runs on copies of one
/// lean store, which holds the problem, the formulas of the stages, and the
/// terms of the critical instances found so far, imported from the store
/// of the strategy that found them: nothing else of a stage's search
/// outlives it.
fn staged(ctx: &Ctx, mut base: Store, cuts: &[tptp::Statement], deadline: Option<Instant>, sat_answer: bool) -> ! {
    let args = ctx.args;
    // a cut may name its premises (see `stage_cuts`): cuts before it, or
    // formulas of the problem, which every stage has anyway
    for (i, c) in cuts.iter().enumerate() {
        for p in c.parents.iter().flatten() {
            if !cuts[..i].iter().any(|d| &d.name == p) && !ctx.statements.iter().any(|s| &s.name == p) {
                println!("% SZS status SyntaxError for {}", ctx.name);
                println!("% --cuts: {} names {}, neither a cut before it nor a formula of the problem", c.name, p);
                std::process::exit(3);
            }
        }
    }
    let n = cuts.len() + 1;
    let mut proved: Vec<tptp::Statement> = Vec::new();
    let mut pairs: Vec<(TermId, TermId)> = Vec::new();
    let mut last: Option<(usize, Finish)> = None;
    for i in 0..n {
        let now = Instant::now();
        let until = deadline.map(|d| now + d.saturating_duration_since(now) / (n - i) as u32);
        // the axioms (the negated conjectures of CNF among them), the cuts
        // proved that the stage takes, and the goal: the cut, or at the end
        // the conjectures
        let mut stmts: Vec<tptp::Statement> =
            ctx.statements.iter().filter(|s| s.role != tptp::Role::Conjecture).cloned().collect();
        let (given, from) = stage_cuts(cuts, i, &proved);
        stmts.extend(given);
        let what = if i < cuts.len() {
            stmts.push(tptp::Statement { role: tptp::Role::Conjecture, ..cuts[i].clone() });
            format!("cut {}{}", cuts[i].name, from)
        } else {
            stmts.extend(ctx.statements.iter().filter(|s| s.role == tptp::Role::Conjecture).cloned());
            format!("the problem{}", from)
        };
        let inputs = match translate::translate(&mut base, &stmts) {
            Ok((inputs, _)) => inputs,
            Err(e) => {
                if args.verbose {
                    println!("% cuts: {}: {}", what, e);
                }
                continue;
            }
        };
        let mark = base.mark();
        let end = run_stage(ctx, &base, &stmts, &inputs, until, sat_answer);
        let ms = now.elapsed().as_millis();
        let note = match end {
            Some((k, fin, st)) if fin.outcome == Outcome::Proved => {
                let core = &fin.proof.as_ref().unwrap().core;
                let mut memo = store::Imported::default();
                for &(e, t, _) in core {
                    let e = base.import_term(&st, mark, e, &mut memo);
                    let t = base.import_term(&st, mark, t, &mut memo);
                    pairs.push((e, t));
                }
                drop(st);
                let note = format!("{} proved by {} in {} ms, {} critical instances", what, args.strategies[k].name(), ms, core.len());
                if i < cuts.len() {
                    proved.push(tptp::Statement { role: tptp::Role::Axiom, ..cuts[i].clone() });
                } else {
                    last = Some((k, fin));
                }
                note
            }
            Some((k, fin, _)) => {
                let note = format!("{} not proved ({:?}, {}) in {} ms", what, fin.outcome, args.strategies[k].name(), ms);
                if i == cuts.len() {
                    last = Some((k, fin));
                }
                note
            }
            None => format!("{} not proved (every strategy stopped) in {} ms", what, ms),
        };
        // as each stage ends: a long run shows how far it got
        if args.verbose {
            println!("% cuts: {}", note);
        }
    }
    let (k, fin) = match last {
        Some((k, fin)) if fin.outcome == Outcome::Proved => (k, fin),
        // the problem is not proved: the answer of its stage (a model of
        // the axioms and the cuts proved is one of the axioms)
        other => {
            let (k, fin) = other.unwrap_or((0, Finish::stopped()));
            let note = format!("{} of {} cuts proved, not the problem", proved.len(), cuts.len());
            let ctx = Ctx { cut_note: Some(note), ..*ctx };
            std::process::exit(report(&ctx, k, &base, fin).unwrap_or(1) as i32);
        }
    };
    // the merged proof: the instances of all the stages, against the
    // problem's own inputs (translated in the base store at the start)
    let opts = options(args, args.strategies[k], deadline, sat_answer);
    let (proof, merged) = {
        let mut s = Search::with_instances(&mut base, ctx.inputs, &opts, &pairs);
        if s.satisfiable() == Some(true) {
            // the stages compose: this would be a bug
            println!("% --cuts: the critical instances of the stages do not refute the problem");
            let ctx = Ctx { cut_note: None, ..*ctx };
            std::process::exit(report(&ctx, k, &base, Finish::stopped()).unwrap_or(1) as i32);
        }
        let proof = s.proof();
        (proof, s.stats.certify_ms)
    };
    let note = format!(
        "{} of {} cuts proved; the stages' {} critical instances refute the problem, {} of them in the proof (certify {} ms)",
        proved.len(),
        cuts.len(),
        proof.total_instances,
        proof.core.len(),
        merged
    );
    let fin = Finish { proof: Some(proof), ..fin };
    let ctx = Ctx { cut_note: Some(note), ..*ctx };
    std::process::exit(report(&ctx, k, &base, fin).unwrap_or(1) as i32)
}

/// The cuts proved that stage `i` takes (the problem's stage when `i` is
/// past the cuts), and how to say so (empty when it takes them all). A cut
/// that names its premises, by the parents of an `inference` annotation as
/// in a TSTP derivation, takes those of them that are proved; one that
/// names none takes all the cuts before it. The problem's stage takes the
/// cuts that no cut names, the ends of the chains, or all of them when no
/// cut names any.
fn stage_cuts(cuts: &[tptp::Statement], i: usize, proved: &[tptp::Statement]) -> (Vec<tptp::Statement>, String) {
    let keep: Vec<&tptp::Statement> = match cuts.get(i) {
        Some(c) => match &c.parents {
            Some(ps) => proved.iter().filter(|d| ps.contains(&d.name)).collect(),
            None => return (proved.to_vec(), String::new()),
        },
        None if cuts.iter().any(|c| c.parents.is_some()) => {
            let named: std::collections::HashSet<&str> =
                cuts.iter().flat_map(|c| c.parents.iter().flatten()).map(|s| s.as_str()).collect();
            proved.iter().filter(|d| !named.contains(d.name.as_str())).collect()
        }
        None => return (proved.to_vec(), String::new()),
    };
    let names: Vec<&str> = keep.iter().map(|d| d.name.as_str()).collect();
    let from = if names.is_empty() { " (from no cut)".to_string() } else { format!(" (from {})", names.join(", ")) };
    (keep.into_iter().cloned().collect(), from)
}

/// One stage of `--cuts`: the strategies on `statements`, translated in
/// `base` as `inputs`, each on its own copy of `base`, until one of them
/// ends the stage. The strategy that ended it, how, and its store (None if
/// every strategy stopped without an answer). Its proof is flat and only
/// its core is taken: `staged` certifies the merged proof.
fn run_stage(
    ctx: &Ctx,
    base: &Store,
    statements: &[tptp::Statement],
    inputs: &[translate::Input],
    deadline: Option<Instant>,
    sat_answer: bool,
) -> Option<(usize, Finish, Store)> {
    let args = ctx.args;
    let opts: Vec<Options> = args
        .strategies
        .iter()
        .map(|&s| Options { certify: false, proof_form: ProofForm::Flat, ..options(args, s, deadline, sat_answer) })
        .collect();
    let mut stores: Vec<Store> = opts.iter().map(|_| base.clone()).collect();
    let lifted = lift_all(&mut stores, &opts, statements);
    let stage = Stage { stop: AtomicBool::new(false), end: Mutex::new(None) };
    let sctx = Ctx { statements, inputs, opts: &opts, has_conjecture: true, stage: Some(&stage), cut_note: None, ..*ctx };
    run_all(&sctx, &mut stores, lifted);
    let (k, fin) = stage.end.into_inner().unwrap()?;
    Some((k, fin, stores.swap_remove(k)))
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
    /// A stage of `--cuts`: the strategy that ends it leaves its answer
    /// here instead of printing it.
    stage: Option<&'a Stage>,
    /// `--cuts`, for -v: what the stages came to (each stage's own line is
    /// printed as it ends).
    cut_note: Option<String>,
}

/// One stage of `--cuts` (see `run_stage`).
struct Stage {
    /// Set once a strategy has ended the stage: the others stop.
    stop: AtomicBool,
    /// That strategy and how it ended.
    end: Mutex<Option<(usize, Finish)>>,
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
            if ctx.opts[members[i]].unit {
                alive[i] = match lifted[i].take() {
                    Some(l) => s.set_unit(l),
                    None => false,
                };
            }
            if ctx.opts[members[i]].eres {
                alive[i] = match lifted[i].take() {
                    Some(l) => s.set_eres(l),
                    None => false,
                };
            }
            if alive[i] {
                s.start();
            }
        }
        let mut used = vec![Duration::ZERO; searches.len()];
        let (i, outcome) = loop {
            if ctx.stage.map_or(false, |s| s.stop.load(Ordering::Relaxed)) {
                return None;
            }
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
            .or_else(|| searches[i].unit_stats())
            .or_else(|| searches[i].eres_stats())
            .or_else(|| searches.iter().find_map(|s| s.res_stats()).map(|r| format!("{:?}", r)));
        if outcome == Outcome::Proved {
            PROVING.store(true, Ordering::SeqCst);
        }
        let fin = Finish::of(&mut searches[i], outcome, res_stats);
        if let Some(stage) = ctx.stage {
            // a stage of --cuts: `staged` goes on from the first answer
            let mut end = stage.end.lock().unwrap();
            if end.is_none() {
                *end = Some((members[i], fin));
            }
            stage.stop.store(true, Ordering::SeqCst);
            return None;
        }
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
    if f.outcome != Outcome::Proved && PROVING.load(Ordering::SeqCst) {
        return None;
    }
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
        if let Some(note) = &ctx.cut_note {
            println!("% cuts: {}", note);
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
