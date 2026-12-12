//! What εpic prints beside the status: the answers to questions and
//! existential conjectures.

use std::path::Path;
use std::process::Command;

/// The output of epic on an example, with these options.
fn run(options: &[&str], file: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(env!("CARGO_BIN_EXE_epic"))
        .args(["-t", "20"])
        .args(options)
        .arg(root.join("examples").join(file))
        .output()
        .expect("cannot run epic");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// The answer line of an output.
fn answer(out: &str) -> Option<&str> {
    out.lines().find(|l| l.starts_with("% SZS answers"))
}

/// With --answers, a question is answered by the witnesses of the proof,
/// checked: a disjunction, a pair, the witnesses of an axiom, a variable
/// for any value.
#[test]
fn answers() {
    let cases = [
        ("question.p", "eres", "[([f(a)]|[f(b)])|_] for question"),
        ("question.p", "unit:neg", "[[f(eps2)]|_] for question"),
        ("question-pair.p", "eres", "[([a,b]|[b,a])|_] for question-pair"),
        ("question-shared.p", "eres", "[[eps1,eps0(eps1)]|_] for question-shared"),
        ("question-any.p", "eres", "[[X1]|_] for question-any"),
    ];
    for (file, strategy, want) in cases {
        let out = run(&["--answers", "-s", strategy], file);
        let want = format!("% SZS answers Tuple {want}");
        assert_eq!(answer(&out), Some(want.as_str()), "{file} with {strategy}:\n{out}");
    }
    // what the epsilon symbols of an answer stand for
    let out = run(&["--answers", "-s", "unit:neg", "--no-proof"], "question.p");
    assert!(out.contains("\n% eps2 = @+[X0] : ~ ~ p(X0)\n"), "{out}");
    // the answer to the drinker's conjecture is anyone who does not drink,
    // whichever strategy proves it
    let out = run(&["--answers", "--no-proof"], "drinker.p");
    assert_eq!(answer(&out), Some("% SZS answers Tuple [[eps0]|_] for drinker"), "{out}");
    assert!(out.contains("\n% eps0 = @+[X0] : ~ d(X0)\n"), "{out}");
    // no answer without the option, nor without a checked proof
    assert_eq!(answer(&run(&["-s", "eres"], "drinker.p")), None);
    let out = run(&["--answers", "--no-certify", "-s", "eres", "-v"], "question.p");
    assert_eq!(answer(&out), None, "{out}");
    assert!(out.contains("% no answer: the proof is not checked"), "{out}");
}
