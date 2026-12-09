//! The command line.

use crate::instgen;
use crate::strategy::{self, Strategy};
use std::path::PathBuf;
use std::str::FromStr;

const USAGE: &str = "\
usage: epic [options] FILE

FILE is a TPTP problem: FOF or CNF, which may have epsilon terms @+[X] : F,
or THF without type variables.

  -t, --time SECONDS    time limit (default 300; 0: none)
      --tptp-root DIR   where include() files are looked up (also $TPTP)
      --no-proof        do not print the proof
      --no-certify      do not check the proof
  -v, --verbose         print statistics
      --trace           print every critical formula as it is added (stderr)
      --print-tptp      print the problem, includes expanded, and stop
  -h, --help            print this

Strategies:
  -s, --strategies LIST run these side by side; names separated by commas:
                          fifo, cost  instance generation, literals expanded
                                      in order, or cheapest first
                          unit        unit-resulting epsilon resolution
                          eres        epsilon resolution
                        with settings, as unit:neg:w48 or eres:nosel:
                          fifo:axioms, cost:axioms
                                      equality by its axioms
                          unit:wN     heaviest fact kept (64)
                          unit:vN     most distinct variables in a fact
                          unit:rN     lightest facts taken per oldest one (4)
                          unit:neg    derive negative facts too
                          unit:size   take facts by derivation size first
                          unit:lazy   subsumption only when a fact is taken
                          unit:axioms equality by its axioms
                          eres:wN     heaviest clause kept (1000)
                          eres:aN     oldest clauses given, of every nine (1)
                          eres:nosel  no literal selection
                          eres:head   a positive literal greater than the
                                      others is the only one resolved on
                          eres:depth  the age picks take the shallowest
                                      clause, the lightest of them
                          eres:axioms equality by its axioms
                        in higher-order problems also:
                          NAME:lam    try lambda terms of common shapes
                          NAME:noext  no extensionality
                          eres:pattern
                                      make lambda terms that unify
                        default, also called epsilon:
                          fifo,cost,eres,eres:nosel,unit:w32:r8,unit:neg,
                          unit:r16,unit:v5
                        for problems with equality:
                          fifo,cost,eres,eres:nosel,eres:head:depth:a7,
                          unit:r16,cost:axioms,unit:neg:axioms
                        and for higher-order problems:
                          cost,fifo:lam,fifo:noext,eres,eres:lam:pattern,
                          eres:lam:noext,unit:w32:r8,unit:neg
      --cores N         threads; strategy k runs on thread k mod N (default:
                        one per strategy, at most the cores available)
      --shares LIST     relative time of each strategy on a shared thread

Instance generation:
      --batch N         most instances added per round (2048)
      --max-weight N    heaviest witness (400)
      --age-ratio N     cheapest conflicts taken per oldest one (1)
";

pub struct Args {
    pub file: PathBuf,
    /// Seconds; 0: no limit.
    pub time: f64,
    pub root: Option<PathBuf>,
    pub proof: bool,
    pub certify: bool,
    pub verbose: bool,
    pub trace: bool,
    pub print_tptp: bool,
    /// The strategies run side by side, and those for a higher-order
    /// problem.
    pub strategies: Vec<Strategy>,
    pub equality: Vec<Strategy>,
    pub higher_order: Vec<Strategy>,
    /// Relative share of the time of each strategy (default: equal).
    pub shares: Vec<f64>,
    /// Threads, at most one per strategy.
    pub cores: usize,
    pub instgen: instgen::Options,
}

/// What the arguments ask for.
pub enum Command {
    Run(Box<Args>),
    Help,
}

pub fn usage() -> &'static str {
    USAGE
}

/// Parse the arguments (without the program's name).
pub fn parse(args: impl Iterator<Item = String>) -> Result<Command, String> {
    let mut a = Args {
        file: PathBuf::new(),
        time: 300.0,
        root: None,
        proof: true,
        certify: true,
        verbose: false,
        trace: false,
        print_tptp: false,
        strategies: Vec::new(),
        equality: Vec::new(),
        higher_order: Vec::new(),
        shares: Vec::new(),
        cores: 0,
        instgen: instgen::Options { batch: 2048, max_weight: 400, age_ratio: 1, cheapest_first: false },
    };
    let mut file = None;
    let mut strategies = "epsilon".to_string();
    let mut args = args;
    while let Some(arg) = args.next() {
        let mut value = || args.next().ok_or_else(|| format!("{arg} needs a value"));
        match arg.as_str() {
            "-h" | "--help" => return Ok(Command::Help),
            "-t" | "--time" => a.time = parse_value(&arg, &value()?)?,
            "--tptp-root" => a.root = Some(PathBuf::from(value()?)),
            "--no-proof" => a.proof = false,
            "--no-certify" => a.certify = false,
            "-v" | "--verbose" => a.verbose = true,
            "--trace" => a.trace = true,
            "--print-tptp" => a.print_tptp = true,
            "-s" | "--strategies" => strategies = value()?,
            "--cores" => a.cores = parse_value(&arg, &value()?)?,
            "--shares" => {
                a.shares = value()?.split(',').map(|x| parse_value(&arg, x)).collect::<Result<_, _>>()?
            }
            "--batch" => a.instgen.batch = parse_value::<usize>(&arg, &value()?)?.max(1),
            "--max-weight" => a.instgen.max_weight = parse_value(&arg, &value()?)?,
            "--age-ratio" => a.instgen.age_ratio = parse_value(&arg, &value()?)?,
            s if s.starts_with('-') => return Err(format!("unknown option {s}")),
            _ if file.is_some() => return Err("more than one file".into()),
            _ => file = Some(PathBuf::from(arg)),
        }
    }
    a.file = file.ok_or("no file")?;
    if !(a.time >= 0.0 && a.time.is_finite()) {
        return Err("the time limit must not be negative".into());
    }
    a.strategies = parse_strategies(&strategies, &strategy::DEFAULT)?;
    a.equality = parse_strategies(&strategies, &strategy::EQUALITY)?;
    a.higher_order = parse_strategies(&strategies, &strategy::HIGHER_ORDER)?;
    if a.cores == 0 {
        a.cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    }
    a.cores = a.cores.min(a.strategies.len());
    Ok(Command::Run(Box::new(a)))
}

fn parse_value<T: FromStr>(option: &str, value: &str) -> Result<T, String> {
    value.parse().map_err(|_| format!("{option}: bad value {value}"))
}

/// The strategies of a list, where `epsilon` stands for `default`.
fn parse_strategies(list: &str, default: &[&str]) -> Result<Vec<Strategy>, String> {
    let names =
        list.split(',').flat_map(|name| if name == "epsilon" { default.to_vec() } else { vec![name] });
    names.map(|name| Strategy::parse(name).ok_or_else(|| format!("unknown strategy {name}"))).collect()
}
