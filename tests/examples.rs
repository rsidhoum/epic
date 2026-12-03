//! Runs the prover on every problem of `examples/` and compares the SZS
//! status with `tests/expected.txt`. A proof must come with a refutation
//! that the RUP checker accepted.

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
        } else if (got == "Theorem" || got == "Unsatisfiable") && !stdout.contains("checked by reverse unit propagation") {
            failures.push(format!("{}: proof not checked", file));
        }
    }
    assert!(count > 0, "no examples listed");
    assert!(failures.is_empty(), "{} of {} examples failed:\n{}", failures.len(), count, failures.join("\n"));
}
