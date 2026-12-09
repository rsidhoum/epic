//! Runs the prover on every problem of `examples/` and compares the SZS
//! status with `tests/expected.txt` (further columns there are options). A
//! proof must be a TSTP derivation whose refutation the RUP checker accepted.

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
        if got != want {
            failures.push(format!("{}: expected {}, got {}", file, want, got));
        } else if (got == "Theorem" || got == "Unsatisfiable")
            && !stdout.contains("checked by reverse unit propagation")
        {
            failures.push(format!("{}: proof not checked", file));
        } else if (got == "Theorem" || got == "Unsatisfiable")
            && let Err(e) = check_derivation(&stdout)
        {
            failures.push(format!("{}: {}", file, e));
        }
    }
    assert!(count > 0, "no examples listed");
    assert!(failures.is_empty(), "{} of {} examples failed:\n{}", failures.len(), count, failures.join("\n"));
}

/// The shape of a TSTP derivation: annotated formulas with unique names,
/// each with a source, whose parents come before them, ending in `$false`.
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
        } else if !l.contains("introduced(") && !l.contains("file(") {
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
