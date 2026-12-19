//! The command line.

use crate::strategy::Strategy;
use crate::{instgen, schedule};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Duration;

/// What `--help` prints: what most runs need, on one 80x24 screen with
/// the command above it and the prompt below; docs/usage.md and
/// docs/strategies.md have the rest. tests/output.rs checks its size, and
/// `crate::documented` that the options, strategies and pages it names
/// exist.
pub const HELP: &str = "\
usage: epic [options] FILE...

FILE is a TPTP problem: FOF or CNF, which may have epsilon terms @+[X] : F,
or THF without type variables. Several problems run one after the other.

  -t, --time SECONDS     time limit of each problem (default 300; 0: none)
  -s, --strategies LIST  run these side by side, as eres,unit:neg:w48; the
                         searches are fifo, cost, unit, eres, herbrand, fmb
                         (default: the schedule for the class of the problem)
      --list FILE        also run the problems of FILE, one path per line
      --tptp-root DIR    where include() files are looked up (also $TPTP)
      --no-proof         do not print the proof or the model
  -v, --verbose          also print the class of the problem and statistics
  -h, --help             print this help
  -V, --version          print the version

Every option, status and exit code: docs/usage.md
Every strategy and setting: docs/strategies.md
More: docs/search.md, sat.md, equality.md, proofs.md, epsilon-terms.md
Online: https://github.com/rsidhoum/epic/tree/main/docs
";

pub struct Args {
    /// The problems: with more than one, each runs in a child process.
    pub files: Vec<PathBuf>,
    /// The arguments without the problems: those of each child process.
    pub child_args: Vec<String>,
    /// Seconds; 0: no limit.
    pub time: f64,
    /// Seconds: when the searches stop, if before 95% of `time`.
    pub soft_time: Option<f64>,
    pub root: Option<PathBuf>,
    pub proof: bool,
    pub certify: bool,
    /// Print the proof also as a DOT graph.
    pub proof_graph: bool,
    pub verbose: bool,
    pub trace: bool,
    pub print_tptp: bool,
    pub print_translation: bool,
    pub print_clauses: bool,
    pub print_strategies: bool,
    /// Read questions as conjectures.
    pub answers: bool,
    /// Say when the axioms alone are contradictory.
    pub cax: bool,
    /// Shuffle the input with this seed.
    pub shuffle: Option<u64>,
    /// The file of hints.
    pub hints: Option<PathBuf>,
    /// Where to write the derived clauses of a proof, as hints.
    pub save_hints: Option<PathBuf>,
    /// The strategies run side by side: the schedule's for the class of
    /// the problem (`choose`).
    pub strategies: Vec<Strategy>,
    /// The list of `--strategies`.
    list: Vec<Entry>,
    /// The schedule: per pattern of classes, the strategies that
    /// `default` stands for.
    pub schedule: Vec<(String, Vec<Strategy>)>,
    /// Relative share of the time of each strategy (default: equal).
    pub shares: Vec<f64>,
    /// Threads, at most one per strategy.
    pub cores: usize,
    /// Run a schedule again, with doubled times, while time is left.
    pub repeat: bool,
    /// Run each strategy in a child process.
    pub processes: bool,
    /// Megabytes: of a child process, or of the store of a search.
    pub memory_limit: Option<usize>,
    pub instgen: instgen::Options,
}

/// A name of the list of `--strategies`.
enum Entry {
    /// The strategies of the schedule for the class of the problem.
    Default,
    /// The searches for models that apply to the class.
    Models,
    One(Box<Strategy>),
}

/// What the arguments ask for.
pub enum Command {
    Run(Box<Args>),
    Help,
    Version,
}

/// Parse the arguments (without the program's name).
pub fn parse(args: impl Iterator<Item = String>) -> Result<Command, String> {
    let mut a = Args {
        files: Vec::new(),
        child_args: Vec::new(),
        time: 300.0,
        soft_time: None,
        root: None,
        proof: true,
        certify: true,
        proof_graph: false,
        verbose: false,
        trace: false,
        print_tptp: false,
        print_translation: false,
        print_clauses: false,
        print_strategies: false,
        answers: false,
        cax: false,
        shuffle: None,
        hints: None,
        save_hints: None,
        strategies: Vec::new(),
        list: Vec::new(),
        schedule: Vec::new(),
        shares: Vec::new(),
        cores: 0,
        repeat: false,
        processes: false,
        memory_limit: None,
        instgen: instgen::Options {
            batch: 2048,
            max_weight: 400,
            age_ratio: 1,
            cheapest_first: false,
            dismatching: false,
            activity: 0,
            selection: instgen::Criteria::default(),
            plan: None,
            learn: 0,
            learn_factor: 2,
            grounding: instgen::Grounding::First,
            sorts: false,
            soft: false,
            subsumption: false,
            model: false,
            nofacts: false,
        },
    };
    let mut strategies = "default".to_string();
    let mut table = None;
    let mut scale: f64 = 1.0;
    let mut args = args;
    let mut kept = Vec::new();
    while let Some(arg) = args.next() {
        kept.push(arg.clone());
        let mut value = || {
            let v = args.next().ok_or_else(|| format!("{arg} needs a value"))?;
            kept.push(v.clone());
            Ok::<String, String>(v)
        };
        match arg.as_str() {
            "-h" | "--help" => return Ok(Command::Help),
            "-V" | "--version" => return Ok(Command::Version),
            "-t" | "--time" => a.time = parse_value(&arg, &value()?)?,
            "--soft-time" => a.soft_time = Some(parse_value(&arg, &value()?)?),
            "--tptp-root" => a.root = Some(PathBuf::from(value()?)),
            "--list" => {
                let list = value()?;
                // a child runs one problem: not the list
                kept.truncate(kept.len() - 2);
                a.files.extend(read_list(&list)?);
            }
            "--no-proof" => a.proof = false,
            "--no-certify" => a.certify = false,
            "--proof-graph" => a.proof_graph = true,
            "-v" | "--verbose" => a.verbose = true,
            "--trace" => a.trace = true,
            "--print-tptp" => a.print_tptp = true,
            "--print-translation" => a.print_translation = true,
            "--print-clauses" => a.print_clauses = true,
            "--print-strategies" => a.print_strategies = true,
            "--answers" => a.answers = true,
            "--cax" => a.cax = true,
            "--shuffle" => a.shuffle = Some(parse_value(&arg, &value()?)?),
            "--hints" => a.hints = Some(PathBuf::from(value()?)),
            "--save-hints" => a.save_hints = Some(PathBuf::from(value()?)),
            "-s" | "--strategies" => strategies = value()?,
            "--schedule" => table = Some(value()?),
            "--cores" => a.cores = parse_value(&arg, &value()?)?,
            "--repeat" => a.repeat = true,
            "--time-scale" => scale = parse_value(&arg, &value()?)?,
            "--processes" => a.processes = true,
            "--memory-limit" => a.memory_limit = Some(parse_value(&arg, &value()?)?),
            "--shares" => {
                a.shares = value()?.split(',').map(|x| parse_value(&arg, x)).collect::<Result<_, _>>()?
            }
            "--batch" => a.instgen.batch = parse_value::<usize>(&arg, &value()?)?.max(1),
            "--max-weight" => a.instgen.max_weight = parse_value(&arg, &value()?)?,
            "--age-ratio" => a.instgen.age_ratio = parse_value(&arg, &value()?)?,
            s if s.starts_with('-') => return Err(format!("unknown option {s}")),
            _ => {
                kept.pop();
                a.files.push(PathBuf::from(arg));
            }
        }
    }
    if a.files.is_empty() {
        return Err("no file".into());
    }
    a.child_args = kept;
    if !(a.time >= 0.0 && a.time.is_finite()) {
        return Err("the time limit must not be negative".into());
    }
    if a.soft_time.is_some_and(|s| !(s >= 0.0 && s.is_finite())) {
        return Err("the soft time limit must not be negative".into());
    }
    if !(scale > 0.0 && scale.is_finite()) {
        return Err("the time scale must be positive".into());
    }
    let mut rules = match table {
        Some(file) => schedule::read(Path::new(&file))?,
        None => Vec::new(),
    };
    rules.extend(schedule::builtin());
    for (pattern, names) in rules {
        let list = names.iter().map(|name| parse_strategy(name, scale)).collect::<Result<_, _>>()?;
        a.schedule.push((pattern, list));
    }
    a.list = strategies
        .split(',')
        .map(|name| match name {
            "default" => Ok(Entry::Default),
            "models" => Ok(Entry::Models),
            _ => parse_strategy(name, scale).map(|s| Entry::One(Box::new(s))),
        })
        .collect::<Result<_, _>>()?;
    if a.cores == 0 {
        a.cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    }
    Ok(Command::Run(Box::new(a)))
}

impl Args {
    /// Takes the strategies of `--strategies` for a problem of this class,
    /// where `default` stands for those of the schedule and `models` for
    /// the searches for models that apply, at most one thread each; the
    /// pattern that matched. The list may be empty.
    pub fn choose(&mut self, class: &str) -> &str {
        let k = self.schedule.iter().position(|(pattern, _)| schedule::matches(pattern, class));
        // the last built-in rule matches every class
        let (pattern, default) = &self.schedule[k.unwrap_or(self.schedule.len() - 1)];
        let models = schedule::models(class).iter().filter_map(|name| Strategy::parse(name));
        let models: Vec<Strategy> = models.collect();
        self.strategies = self
            .list
            .iter()
            .flat_map(|entry| match entry {
                Entry::Default => default.clone(),
                Entry::Models => models.clone(),
                Entry::One(s) => vec![(**s).clone()],
            })
            .collect();
        self.cores = self.cores.min(self.strategies.len());
        pattern
    }
}

/// The problems of a file of `--list`: one path per line, but empty lines
/// and those that start with `#`.
fn read_list(file: &str) -> Result<Vec<PathBuf>, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("--list {file}: {e}"))?;
    let lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'));
    Ok(lines.map(PathBuf::from).collect())
}

fn parse_value<T: FromStr>(option: &str, value: &str) -> Result<T, String> {
    value.parse().map_err(|_| format!("{option}: bad value {value}"))
}

/// The strategy `name`; its time, if it has one, is multiplied by `scale`
/// (`--time-scale`). With 1 nothing is done, so that the strategy keeps
/// its time and its name to the last digit. The search, `--repeat`,
/// `--processes` and `--print-strategies` only see the scaled time: a
/// child of `--processes` gets it as its time limit, not the scale.
fn parse_strategy(name: &str, scale: f64) -> Result<Strategy, String> {
    let s = Strategy::parse(name).ok_or_else(|| format!("unknown strategy {name}"))?;
    match s.time() {
        Some(t) if scale != 1.0 => match Duration::try_from_secs_f64(t.as_secs_f64() * scale) {
            Ok(t) if !t.is_zero() => Ok(s.with_time(Some(t))),
            _ => Err(format!("--time-scale {scale}: the time of {name} is out of range")),
        },
        _ => Ok(s),
    }
}
