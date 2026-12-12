//! Runs several problems (`epic FILE FILE ...`), each in a child process
//! of its own: εpic itself, given the same options and one problem. A run
//! needs a process of its own: it ends its process when a strategy
//! reports or at the time limit, and what it has reported is known to the
//! whole process. The children run one after the other; their output is
//! printed as it comes, and a last line counts their statuses.

use crate::cli::Args;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};

/// How long past its time limit a child may run before it is killed: its
/// own watchdog ends it at the limit.
const GRACE: Duration = Duration::from_secs(5);

/// How often the parent looks whether the child has ended.
const POLL: Duration = Duration::from_millis(20);

/// The name of a problem: the name of its file, without the extension.
pub fn name(file: &Path) -> String {
    file.file_stem().map_or_else(|| "problem".into(), |s| s.to_string_lossy().into_owned())
}

/// Runs the problems of `args` one after the other, each in a child
/// process, then prints how many got each status and the time; exit code 0.
pub fn run(args: &Args) -> ExitCode {
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(e) => {
            eprintln!("epic: cannot find its own program: {e}");
            return ExitCode::from(2);
        }
    };
    let start = Instant::now();
    let limit = (args.time > 0.0).then(|| Duration::from_secs_f64(args.time) + GRACE);
    // the statuses, in the order they first came
    let mut counts: Vec<(String, usize)> = Vec::new();
    for file in &args.files {
        let status = one(&exe, args, file, limit);
        match counts.iter_mut().find(|c| c.0 == status) {
            Some(c) => c.1 += 1,
            None => counts.push((status, 1)),
        }
    }
    let counts: Vec<String> = counts.iter().map(|(s, n)| format!("{s} {n}")).collect();
    println!(
        "% problems: {}, {}, {:.1} s",
        args.files.len(),
        counts.join(", "),
        start.elapsed().as_secs_f64()
    );
    ExitCode::SUCCESS
}

/// Runs one problem in a child, whose output is printed line by line; its
/// status. A child killed after `limit` that printed none gets Timeout,
/// one that ended without a status gets Error: a line says so.
fn one(exe: &Path, args: &Args, file: &Path, limit: Option<Duration>) -> String {
    let name = name(file);
    let started = Command::new(exe)
        .args(&args.child_args)
        .arg(file)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .spawn();
    let mut child = match started {
        Ok(child) => child,
        Err(e) => {
            eprintln!("epic: cannot start a process: {e}");
            println!("% SZS status Error for {name}");
            return "Error".into();
        }
    };
    let pipe = child.stdout.take();
    let reader = std::thread::spawn(move || {
        let mut status: Option<String> = None;
        let Some(pipe) = pipe else { return status };
        let mut out = std::io::stdout();
        for line in BufReader::new(pipe).lines() {
            let Ok(line) = line else { break };
            if status.is_none() {
                let word = line.strip_prefix("% SZS status ").and_then(|r| r.split_whitespace().next());
                status = word.map(String::from);
            }
            let _ = writeln!(out, "{line}");
        }
        let _ = out.flush();
        status
    });
    let end = limit.map(|l| Instant::now() + l);
    let mut killed = false;
    loop {
        match child.try_wait() {
            Ok(None) if end.is_some_and(|e| Instant::now() >= e) => {
                let _ = child.kill();
                let _ = child.wait();
                killed = true;
                break;
            }
            Ok(None) => std::thread::sleep(POLL),
            Ok(Some(_)) | Err(_) => break,
        }
    }
    let status = reader.join().ok().flatten();
    status.unwrap_or_else(|| {
        let status = if killed { "Timeout" } else { "Error" };
        println!("% SZS status {status} for {name}");
        status.into()
    })
}
