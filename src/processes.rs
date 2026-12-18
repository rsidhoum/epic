//! Runs each strategy in a child process of its own (`--processes`), so
//! that the memory of one cannot end the others. A child is εpic itself,
//! given one strategy with `-s` and its time with `-t`; it writes to a
//! pipe. The strategies run in turn, as a schedule (`run::Turns`), at most
//! `--cores` at a time. The first child that ends with a proof or a model,
//! checked in the child as in any run, has its output printed, and the
//! others are killed.

use crate::cli::Args;
use crate::run::{self, Turn, Turns};
use crate::strategy::Strategy;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::{Duration, Instant};

/// How often the parent looks at its children when none has ended.
const POLL: Duration = Duration::from_millis(20);

/// The shortest time worth starting a child for.
const SHORTEST: Duration = Duration::from_millis(10);

/// How long a child over the memory limit has to end by itself, with its
/// statistics, before the parent kills it.
const MEMORY_GRACE: Duration = Duration::from_secs(1);

/// The children end this long before the time limit, so that none is left
/// when the parent ends.
const LAST: Duration = Duration::from_millis(100);

/// A child process and the strategy it runs.
struct Running {
    id: usize,
    /// The number of its strategy in the list.
    number: usize,
    strategy: Strategy,
    child: Child,
    /// Its time is what is left of the run's, not a slice of its own.
    to_the_end: bool,
    /// When the parent first saw it over the memory limit (it is killed if
    /// it still is `MEMORY_GRACE` later), unless it has gone under since.
    over_since: Option<Instant>,
    /// Killed for its memory.
    over_memory: bool,
}

/// Runs the strategies of `args` in child processes; the exit code.
pub fn run(args: &Args, name: &str, start: Instant) -> u8 {
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(e) => {
            eprintln!("epic: cannot find its own program: {e}");
            return 2;
        }
    };
    let turns = Turns::new(&args.strategies, args.repeat);
    let end = (args.time > 0.0).then(|| start + Duration::from_secs_f64(args.time).saturating_sub(LAST));
    let soft = args.soft_time.map(|s| start + Duration::from_secs_f64(s));
    let (tx, rx) = mpsc::channel::<(usize, Vec<u8>)>();
    let mut running: Vec<Running> = Vec::new();
    // how each child ended, and what it said of itself, for -v
    let mut ends: Vec<String> = Vec::new();
    let mut stops: Vec<String> = Vec::new();
    let mut out_of_time = false;
    // some child ran out of memory
    let mut memory = false;
    let mut ids = 0..;
    loop {
        while running.len() < args.cores
            && !out_of_time
            && let Turn::Run(number, strategy) = turns.turn()
        {
            let now = Instant::now();
            let left = end.map(|e| e.saturating_duration_since(now));
            let slice = strategy.time().filter(|&t| left.is_none_or(|l| t < l));
            let time = slice.or(left);
            // the searches stop at the soft limit, the checks later
            let soft = soft.map(|s| s.saturating_duration_since(now)).filter(|&s| time.is_none_or(|t| s < t));
            if time.into_iter().chain(soft).any(|t| t < SHORTEST) {
                turns.stopped(number, false);
                out_of_time = true;
                continue;
            }
            let mut child = match spawn(&exe, args, &strategy, time, soft) {
                Ok(child) => child,
                Err(e) => {
                    eprintln!("epic: cannot start a process: {e}");
                    turns.stopped(number, false);
                    continue;
                }
            };
            let id = ids.next().unwrap_or(0);
            if let Some(mut pipe) = child.stdout.take() {
                let tx = tx.clone();
                std::thread::spawn(move || {
                    let mut out = Vec::new();
                    let _ = pipe.read_to_end(&mut out);
                    let _ = tx.send((id, out));
                });
            }
            let to_the_end = slice.is_none();
            running.push(Running {
                id,
                number,
                strategy: *strategy,
                child,
                to_the_end,
                over_since: None,
                over_memory: false,
            });
        }
        if running.is_empty() {
            break;
        }
        if let Some(mb) = args.memory_limit {
            for r in running.iter_mut().filter(|r| !r.over_memory) {
                let over = resident(r.child.id()).is_some_and(|kb| kb > mb.saturating_mul(1024));
                r.over_since = if over { r.over_since.or(Some(Instant::now())) } else { None };
                if r.over_since.is_some_and(|t| t.elapsed() >= MEMORY_GRACE) {
                    let _ = r.child.kill();
                    r.over_memory = true;
                }
            }
        }
        let (id, out) = match rx.recv_timeout(POLL) {
            Ok(message) => message,
            Err(RecvTimeoutError::Timeout) if end.is_some_and(|e| Instant::now() >= e) => {
                kill(&mut running);
                out_of_time = true;
                break;
            }
            Err(RecvTimeoutError::Timeout) => continue,
            Err(RecvTimeoutError::Disconnected) => break,
        };
        let Some(i) = running.iter().position(|r| r.id == id) else { continue };
        let mut r = running.remove(i);
        let exit = r.child.wait().ok();
        let text = String::from_utf8_lossy(&out);
        let status = text.lines().find_map(|l| l.strip_prefix("% SZS status ")?.split_whitespace().next());
        let code = exit.and_then(|e| e.code());
        match (status, code) {
            (
                Some(
                    "Theorem"
                    | "Unsatisfiable"
                    | "ContradictoryAxioms"
                    | "Satisfiable"
                    | "CounterSatisfiable",
                ),
                Some(0),
            )
            | (Some(_), Some(3)) => {
                kill(&mut running);
                print_answer(args, &r, &text);
                return code.map_or(1, |c| c as u8);
            }
            (Some("Timeout"), _) if !r.to_the_end => turns.stopped(r.number, true),
            (Some("Timeout"), _) => {
                out_of_time = true;
                turns.stopped(r.number, false);
            }
            _ => turns.stopped(r.number, false),
        }
        let how = if r.over_memory { "memory".to_string() } else { how(status, exit) };
        memory |= r.over_memory || status == Some("MemoryOut");
        if args.verbose {
            stops.push(stopped(args, &r, &text, &how));
        }
        ends.push(format!("{} {how}", r.strategy));
    }
    if run::claim_report() {
        let mut out = std::io::stdout().lock();
        let status = match (out_of_time, memory) {
            (true, _) => "Timeout",
            (false, true) => "MemoryOut",
            (false, false) => "GaveUp",
        };
        let _ = writeln!(out, "% SZS status {status} for {name}");
        if !out_of_time {
            let _ = writeln!(out, "% Every strategy stopped without an answer.");
        }
        if let (false, true, Some(mb)) = (out_of_time, memory, args.memory_limit) {
            let _ = writeln!(out, "% The memory of a child was over its limit, {mb} MB.");
        }
        if args.verbose {
            let _ = writeln!(out, "% processes: {}", ends.join(", "));
        }
        if args.verbose && !out_of_time {
            for text in &stops {
                let _ = writeln!(out, "{text}");
            }
        }
        let _ = out.flush();
    }
    1
}

/// Starts a child that runs `strategy` for `time` (none: no limit), its
/// search for `soft` if given, its output on a pipe.
fn spawn(
    exe: &Path,
    args: &Args,
    strategy: &Strategy,
    time: Option<Duration>,
    soft: Option<Duration>,
) -> std::io::Result<Child> {
    let mut c = Command::new(exe);
    c.arg("-t").arg(time.map_or(0.0, |t| t.as_secs_f64()).to_string());
    if let Some(soft) = soft {
        c.arg("--soft-time").arg(soft.as_secs_f64().to_string());
    }
    c.arg("-s").arg(strategy.with_time(None).to_string());
    c.args(["--cores", "1"]);
    // the child ends by itself with its statistics, before the parent
    // kills it
    if let Some(mb) = args.memory_limit {
        c.arg("--memory-limit").arg(mb.to_string());
    }
    if let Some(root) = &args.root {
        c.arg("--tptp-root").arg(root);
    }
    let flags = [
        (!args.proof, "--no-proof"),
        (!args.certify, "--no-certify"),
        (args.verbose, "-v"),
        (args.answers, "--answers"),
        (args.cax, "--cax"),
        (args.proof_graph, "--proof-graph"),
    ];
    c.args(flags.iter().filter(|f| f.0).map(|f| f.1));
    if args.trace {
        c.arg("--trace");
    }
    if let Some(seed) = args.shuffle {
        c.arg("--shuffle").arg(seed.to_string());
    }
    if let Some(file) = &args.hints {
        c.arg("--hints").arg(file);
    }
    // the child that proves writes the file
    if let Some(file) = &args.save_hints {
        c.arg("--save-hints").arg(file);
    }
    let o = &args.instgen;
    c.arg("--batch").arg(o.batch.to_string());
    c.arg("--max-weight").arg(o.max_weight.to_string());
    c.arg("--age-ratio").arg(o.age_ratio.to_string());
    c.arg(&args.files[0]);
    c.stdin(Stdio::null()).stdout(Stdio::piped()).spawn()
}

/// The resident memory of a process, in kB (`VmRSS` in /proc).
pub fn resident(process: impl std::fmt::Display) -> Option<usize> {
    let status = std::fs::read_to_string(format!("/proc/{process}/status")).ok()?;
    let line = status.lines().find_map(|l| l.strip_prefix("VmRSS:"))?;
    line.split_whitespace().next()?.parse().ok()
}

/// Kills the children, and waits for them to end.
fn kill(running: &mut [Running]) {
    for r in running {
        let _ = r.child.kill();
        let _ = r.child.wait();
    }
}

/// How a child ended, for -v.
fn how(status: Option<&str>, exit: Option<ExitStatus>) -> String {
    match (status, exit.and_then(|e| e.code())) {
        (Some(status), _) => status.to_string(),
        (None, Some(code)) => format!("exit {code}"),
        (None, None) => "killed".to_string(),
    }
}

/// Prints the output of the child that has the answer, from its status
/// on: the parent has printed the features already. Its strategy line says
/// how it was run.
fn print_answer(args: &Args, r: &Running, text: &str) {
    if !run::claim_report() {
        return;
    }
    let mut out = std::io::stdout().lock();
    let from = text.find("% SZS status").unwrap_or(0);
    for line in text[from..].lines() {
        if line.starts_with("% strategy: ") {
            let _ = writeln!(out, "% strategy: {}", how_run(args, r));
        } else {
            let _ = writeln!(out, "{line}");
        }
    }
    let _ = out.flush();
}

/// What a child that ended without an answer says of itself, for -v: how
/// it was run and why it stopped (`how` it ended, unless it says why),
/// then the statistics it printed, if any.
fn stopped(args: &Args, r: &Running, text: &str, how: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    // its own line: why it stopped, or that of the strategy that ran out of
    // time or memory; its statistics follow
    let own = lines.iter().position(|l| l.starts_with("% stopped: ") || l.starts_with("% strategy: "));
    let said = own.and_then(|i| lines[i].strip_prefix("% stopped: ")?.split_once(": ")).map(|(_, why)| why);
    let why = said.unwrap_or(match how {
        "Timeout" => "its time is over",
        "MemoryOut" | "memory" => "its memory is over the limit",
        how => how,
    });
    let mut text = format!("% stopped: {}: {why}", how_run(args, r));
    for line in own.map_or(&[][..], |i| &lines[i + 1..]) {
        text += &format!("\n{line}");
    }
    text
}

/// How a child was run, for -v: its strategy, which it is of the list, and
/// in processes.
fn how_run(args: &Args, r: &Running) -> String {
    let (k, n, cores) = (r.number + 1, args.strategies.len(), args.cores);
    format!("{}, {k} of {n} run in turn in processes, {cores} at a time", r.strategy)
}
