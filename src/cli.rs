//! The command line.

use crate::strategy::Strategy;
use crate::{eres, fmb, herbrand, instgen, schedule, unit};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Duration;

const USAGE: &str = "\
usage: epic [options] FILE...

FILE is a TPTP problem: FOF or CNF, which may have epsilon terms @+[X] : F,
or THF without type variables. With several problems, each runs in a
process of its own with the same options (the time limit is that of each
problem), one after the other, and a last line counts their statuses.

  -t, --time SECONDS    time limit (default 300; 0: none)
      --list FILE       also run the problems of FILE, one path per line
                        (lines that start with # are comments)
      --soft-time SECONDS
                        the searches stop then (default: at 95% of the
                        time limit), so that the check and the printing
                        of a proof found late end before the limit; the
                        check itself stops at 95% of it
      --tptp-root DIR   where include() files are looked up (also $TPTP)
      --no-proof        do not print the proof or the model
      --no-certify      do not check the proof
      --proof-graph     after the proof, print it also as a graph in the
                        DOT language: a node for each formula, an edge
                        from each of its parents
      --answers         print the values of the variables of an
                        existential conjecture that a proof gives, checked
                        by reverse unit propagation; also read a statement
                        of role question as such a conjecture (else it is
                        not supported)
      --cax             say ContradictoryAxioms, not Theorem, when the
                        checked proof does not use the conjecture: the
                        axioms alone are contradictory (looked for first,
                        for at most a second)
  -v, --verbose         print statistics, and first the features of the
                        problem and its class; if every strategy stops
                        without an answer, why each one stopped
      --trace           print every critical formula as it is added (stderr)
      --print-tptp      print the problem, includes expanded, and stop
      --print-translation
                        print the epsilon translation of the problem, as
                        a proof would (the formulas, the choice axioms,
                        the translation of each), and stop
      --print-clauses   print the clauses that eres starts from, with
                        epsilon terms as Skolem terms, and stop
      --print-strategies
                        print the strategies that a run would use on the
                        problem, one per line, their settings in a fixed
                        order (as -s reads them), and stop
      --shuffle SEED    put the formulas, and the operands of &, | and <=> in
                        them, in an order drawn from SEED
      --hints FILE      formulas (fof or cnf) that the search may aim at, never
                        inputs: see the class hint of eres:q=
      --save-hints FILE with a proof by eres or unit, write the clauses it
                        derived (without epsilon terms) to FILE, as hints
                        for a later run
  -h, --help            print this
  -V, --version         print the version

Strategies:
  -s, --strategies LIST run these side by side; names separated by commas:
                          fifo, cost  instance generation, literals expanded
                                      in order, or cheapest first
                          unit        unit-resulting epsilon resolution
                          eres        epsilon resolution
                          herbrand    function-free problems: every
                                      critical formula over the
                                      constants; a model if none
                                      refutes
                          fmb         finite models, size by size
                        with settings, as unit:neg:w48 or eres:nosel:
{settings}                          NAME:sine   keep only the axioms reached from
                                      the conjecture through rare
                                      symbols (SInE)
                          NAME:sineN  the same; a symbol at most N/10
                                      times as common as the rarest of
                                      an axiom reaches it (sine15)
                          NAME:sdN    the same, in at most N rounds
                          NAME:sgN    the same; a symbol in at most N
                                      axioms reaches all of them
                          NAME:gtg    without a conjecture, take for the
                                      goal the last formula and those
                                      with a function symbol found in
                                      no other formula
                          NAME:gtgpN  the same, the last N formulas
                          NAME:gtgsN  the same, those with a function
                                      symbol in at most N formulas
                          NAME:updr   leave out the definitions of
                                      predicates used nowhere else
                          NAME:simp   drop $true, $false and double negations,
                                      merge nested & and |, outside the operands
                                      of <=>, before the search
                          NAME:ms     move quantifiers inward
                                      (miniscoping) before the search
                          NAME:defimp keep p => F or F => p of a
                                      definition p <=> F where p is used
                                      in one polarity only
                          NAME:nodw   every symbol weighs 1 in the order
                                      on terms, also one that an input
                                      equation defines, which then is
                                      not rewritten away
                          NAME:kw=arity2
                                      in the order on terms, a symbol
                                      weighs 1 + its arity squared;
                                      kw=rare: rare symbols weigh more,
                                      1 + log2 of the most occurrences
                                      of a symbol in the inputs - log2
                                      of its own; kw=common: frequent
                                      ones weigh more, 1 + log2 of its
                                      own
                          NAME:kwcN   constants weigh N in the order
                                      (1 <= N <= 65536)
                          NAME:kweN   epsilon symbols weigh N in the
                                      order (1 <= N <= 65536)
                          NAME:prec=BASE
                                      the precedence of the order on
                                      terms: arity (the default: by
                                      arity, then in order of
                                      occurrence), revarity, rare (the
                                      rarer the greater, by
                                      occurrences in the inputs),
                                      common, occ (in order of
                                      occurrence), revocc; then +CLASS
                                      puts a class above the others,
                                      -CLASS below, the first move
                                      first: goal (the symbols of the
                                      goal), eps (epsilon symbols),
                                      const (constants), as in
                                      prec=rare+goal-eps
                          NAME:lpo    the lexicographic path order on
                                      terms, with the precedence of
                                      prec=, instead of the
                                      Knuth-Bendix order: the weights
                                      then play no part
                          NAME:ord=auto
                                      the weights and the precedence
                                      that kw= and prec= do not set
                                      are chosen from the class of
                                      the problem (-v prints them), as
                                      E's automatic orders: for unit
                                      equality (class FU?P with a
                                      unit goal or none) kw=rare and
                                      prec=rare; for the other
                                      first-order problems with
                                      equality and functions
                                      (F??[SP]F) kw=rare; else the
                                      default
                        in higher-order problems also:
                          NAME:lam    try lambda terms of common shapes
                          NAME:noext  no extensionality
                          eres:pattern
                                      make lambda terms that unify
                        by default, those of the schedule for the class of
                        the problem (`default` in a list stands for them):
                          fifo,cost,eres,eres:nosel,unit:w32:r8,unit:neg,
                          unit:r16,unit:v5
                        for problems with equality (classes ???S* ???P*):
                          fifo,cost,eres,eres:nosel,eres:head:depth:a7,
                          unit:r16,cost:axioms,unit:neg:axioms
                        and for higher-order problems (class H*):
                          cost,fifo:lam,fifo:noext,eres,eres:lam:pattern,
                          eres:lam:noext,unit:w32:r8,unit:neg
                        `models` in a list stands for the searches for
                        finite models: fmb,herbrand (with equality: fmb;
                        none for higher-order problems)
      --schedule FILE   rules of FILE before those above, one per line:
                          CLASS-PATTERN: STRATEGY,STRATEGY,...
                        the first rule whose pattern matches the class of
                        the problem gives its strategies; in a pattern ?
                        stands for any letter, * for any letters; lines
                        that start with # or % are comments. The class
                        (printed by -v) has seven letters: F first-order,
                        H higher-order; axiom clauses U unit, H Horn, G
                        general; goal clauses U, H, G, or N for none;
                        equality N none, S some, P pure; E no function
                        but constants after Skolemization, F functions;
                        goal clauses G ground, N not; size by atoms S
                        under 100, M under 1000, L more
      --cores N         threads; strategy k runs on thread k mod N (default:
                        one per strategy, at most the cores available)
      --shares LIST     relative time of each strategy on a shared thread
      NAME@SECONDS      in a list (as eres:sos@0.5): the strategy stops
                        after that time. A list with times is a schedule:
                        each thread runs one strategy at a time and takes
                        the next one of the list when its own stops (one
                        without a time runs until the end); --shares is
                        then not used
      --repeat          once every strategy of a schedule has stopped,
                        run again those that used all their time, with
                        twice the time of the round before
      --time-scale F    multiply the time of every NAME@SECONDS by F; a
                        schedule made for N threads takes as long on C
                        threads with F = C/N
      --processes       run each strategy in a child process of its own
                        (epic with -s and -t), at most --cores at a
                        time, in turn as a schedule: a child that runs
                        out of memory does not end the others
      --memory-limit MB once the resident memory of the process is over
                        MB megabytes (read after the steps of the
                        searches), end with MemoryOut (-v: with the
                        statistics of the strategy that read it); with
                        --processes, each child has the limit, and one
                        still over it a little later is killed

Instance generation:
      --batch N         most instances added per round (2048), unless the
                        strategy sets it (fifo:batchN)
      --max-weight N    heaviest witness (400), unless the strategy sets
                        it (fifo:wN)
      --age-ratio N     cheapest conflicts taken per oldest one (1),
                        unless the strategy sets it (fifo:rN)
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

/// The usage text; each search describes its own settings.
pub fn usage() -> String {
    let settings: String =
        [instgen::SETTINGS, unit::SETTINGS, eres::SETTINGS, herbrand::SETTINGS, fmb::SETTINGS]
            .concat()
            .lines()
            .map(|line| format!("{:26}{line}\n", ""))
            .collect();
    USAGE.replace("{settings}", &settings)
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
