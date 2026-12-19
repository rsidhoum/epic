//! Runs the prover on every problem of `examples/` and compares the SZS
//! status with `tests/expected.txt` (further columns there are options). A
//! proof must be a TSTP derivation whose refutation the RUP checker
//! accepted; a model must have been checked by evaluation.

use std::path::Path;
use std::process::Command;

#[test]
fn examples_have_the_expected_status() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let table = std::fs::read_to_string(root.join("tests/expected.txt")).unwrap();
    let mut failures = Vec::new();
    let mut count = 0;
    for line in table.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')) {
        let mut cols = line.split_whitespace();
        let (file, want) = (cols.next().unwrap(), cols.next().unwrap());
        let out = Command::new(env!("CARGO_BIN_EXE_epic"))
            .args(["-t", "20"])
            .args(cols)
            .arg(root.join("examples").join(file))
            .output()
            .expect("cannot run epic");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let got = stdout
            .lines()
            .find_map(|l| l.strip_prefix("% SZS status ").and_then(|r| r.split_whitespace().next()))
            .unwrap_or("<none>");
        count += 1;
        if out.status.code().is_none() {
            failures.push(format!("{}: {}", file, out.status));
        } else if got != want {
            failures.push(format!("{}: expected {}, got {}", file, want, got));
        } else if ["Theorem", "Unsatisfiable", "ContradictoryAxioms"].contains(&got)
            && !stdout.contains("checked by reverse unit propagation")
        {
            failures.push(format!("{}: proof not checked", file));
        } else if ["Theorem", "Unsatisfiable", "ContradictoryAxioms"].contains(&got)
            && let Err(e) = check_derivation(&stdout)
        {
            failures.push(format!("{}: {}", file, e));
        } else if (got == "Satisfiable" || got == "CounterSatisfiable")
            && !stdout.contains("checked by evaluation")
        {
            failures.push(format!("{}: model not checked", file));
        } else if (got == "Satisfiable" || got == "CounterSatisfiable")
            && !line.contains("--no-proof")
            && let Err(e) = check_model(&stdout)
        {
            failures.push(format!("{}: {}", file, e));
        }
    }
    assert!(count > 0, "no examples listed");
    assert!(failures.is_empty(), "{} of {} examples failed:\n{}", failures.len(), count, failures.join("\n"));
}

/// The searches for models never find one for a theorem of
/// `tests/expected.txt`, 1 s each (`cargo test --release -- --ignored`):
/// fmb and herbrand, then with sorts, then instance generation with
/// `model`, without and with sorts (apart: it proves most of them at
/// once).
#[test]
#[ignore]
fn no_model_for_theorems() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let table = std::fs::read_to_string(root.join("tests/expected.txt")).unwrap();
    let mut files: Vec<&str> = table
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .filter_map(|l| {
            let mut cols = l.split_whitespace();
            let (file, want) = (cols.next()?, cols.next()?);
            (want == "Theorem" || want == "Unsatisfiable").then_some(file)
        })
        .collect();
    files.sort_unstable();
    files.dedup();
    let mut failures = Vec::new();
    let groups = [
        "fmb,herbrand",
        "fmb:sorts,herbrand:sorts",
        "fifo:model,cost:model",
        "fifo:gts:model,cost:gts:model",
    ];
    for strategies in groups {
        for file in &files {
            let out = Command::new(env!("CARGO_BIN_EXE_epic"))
                .args(["-t", "1", "--no-proof", "--strategies", strategies])
                .arg(root.join("examples").join(file))
                .output()
                .expect("cannot run epic");
            let stdout = String::from_utf8_lossy(&out.stdout);
            if stdout.contains("SZS status Satisfiable") || stdout.contains("SZS status CounterSatisfiable") {
                failures.push(format!("{file} ({strategies})"));
            }
        }
    }
    assert!(files.len() > 50, "{} files", files.len());
    assert!(failures.is_empty(), "a model for a theorem: {}", failures.join(", "));
}

/// The clauses that a proof derived, saved with `--save-hints`, are read
/// back by `--hints`: in lrs.p, eres with the bound act14 gives up alone,
/// and proves it with the hints of its own earlier proof.
#[test]
fn saved_hints_guide_a_later_run() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let hints = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lrs-hints.p");
    let status = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_epic"))
            .args(["-t", "20", "--no-proof"])
            .args(args)
            .arg(root.join("examples/lrs.p"))
            .output()
            .expect("cannot run epic");
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        stdout
            .lines()
            .find_map(|l| l.strip_prefix("% SZS status ")?.split_whitespace().next().map(String::from))
    };
    let _ = std::fs::remove_file(&hints);
    let file = hints.to_str().unwrap();
    assert_eq!(status(&["-s", "eres", "--save-hints", file]).as_deref(), Some("Unsatisfiable"));
    let saved = std::fs::read_to_string(&hints).expect("no hints written");
    assert!(saved.contains("cnf(hint1, axiom, (p(f3(a))))."), "{saved}");
    let plan = "eres:act14:q=1age/4hint.w";
    assert_eq!(status(&["-s", plan]).as_deref(), Some("GaveUp"));
    assert_eq!(status(&["-s", plan, "--hints", file]).as_deref(), Some("Unsatisfiable"));
}

/// The shape of a finite model: the domain, then a formula of finite
/// interpretation per symbol, between the SZS output lines.
fn check_model(out: &str) -> Result<(), String> {
    let start = out.find("% SZS output start FiniteModel").ok_or("no model")?;
    let end = out.find("% SZS output end FiniteModel").ok_or("no end of the model")?;
    let mut lines = out[start..end].lines().skip(1).filter(|l| !l.starts_with('%'));
    if !lines.next().is_some_and(|l| l.starts_with("fof(domain,fi_domain,")) {
        return Err("the model does not start with its domain".into());
    }
    for l in lines {
        let role = l.split(',').nth(1).unwrap_or("");
        if !l.starts_with("fof(") || !l.ends_with(").") || !["fi_functors", "fi_predicates"].contains(&role) {
            return Err(format!("not a formula of the model: {l}"));
        }
    }
    Ok(())
}

/// An internal source as the TPTP syntax has it:
/// `introduced(<intro_type>,<useful_info>,<parents>)`, of one of the types
/// `definition`, `tautology`, `assumption` and `theory`, and two lists.
fn internal_source(source: &str) -> Result<(), String> {
    let inner = source.strip_prefix("introduced(").and_then(|s| s.strip_suffix(')'));
    let inner = inner.ok_or_else(|| format!("not an internal source: {source}"))?;
    let mut args = Vec::new();
    let (mut depth, mut from) = (0, 0);
    for (i, c) in inner.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                args.push(&inner[from..i]);
                from = i + 1;
            }
            _ => {}
        }
    }
    args.push(&inner[from..]);
    let list = |s: &str| s.starts_with('[') && s.ends_with(']');
    match args[..] {
        [kind, info, parents]
            if ["definition", "tautology", "assumption", "theory"].contains(&kind)
                && list(info)
                && list(parents) =>
        {
            Ok(())
        }
        _ => Err(format!("not an internal source of the TPTP syntax: {source}")),
    }
}

/// The shape of a TSTP derivation: annotated formulas with unique names,
/// each with a source, whose parents come before them, ending in `$false`.
/// An internal source has the shape that the TPTP syntax gives it.
/// (`tools/check-proof.py` checks the steps themselves, with a prover.)
fn check_derivation(out: &str) -> Result<(), String> {
    let mut inside = false;
    let mut names = std::collections::HashSet::new();
    let mut last = String::new();
    for l in out.lines() {
        if l.starts_with("% SZS output start") {
            inside = true;
            continue;
        }
        if l.starts_with("% SZS output end") {
            break;
        }
        if !inside || l.starts_with('%') || l.trim().is_empty() {
            continue;
        }
        let rest = l
            .strip_prefix("fof(")
            .or_else(|| l.strip_prefix("cnf("))
            .or_else(|| l.strip_prefix("thf("))
            .ok_or_else(|| format!("not an annotated formula: {}", l))?;
        if !rest.ends_with(").") {
            return Err(format!("not an annotated formula: {}", l));
        }
        let name = rest.split(',').next().unwrap_or("").to_string();
        if l.contains("inference(") {
            let open = l.rfind('[').unwrap();
            let close = open + l[open..].find(']').unwrap();
            for p in l[open + 1..close].split(',').filter(|p| !p.is_empty()) {
                if !names.contains(p) {
                    return Err(format!("{}: parent {} does not come before it", name, p));
                }
            }
        } else if let Some(at) = l.rfind(",introduced(") {
            internal_source(&l[at + 1..l.len() - 2]).map_err(|e| format!("{}: {}", name, e))?;
        } else if !l.contains("file(") {
            return Err(format!("{}: no source", name));
        }
        if !names.insert(name.clone()) {
            return Err(format!("{} is named twice", name));
        }
        last = l.to_string();
    }
    if !inside {
        return Err("no proof".into());
    }
    if !last.contains(",$false,") {
        return Err("the derivation does not end in $false".into());
    }
    Ok(())
}
