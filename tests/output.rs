//! What εpic prints beside the status: the answers to questions and
//! existential conjectures, the names of terms in a proof, the proof as a
//! graph, the figures of the proof; and what it prints instead of
//! searching: the translation, the clauses, the strategies with their
//! times; what it prints for several problems; and its help, and what it
//! prints for a bad command line.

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
        ("tgt-question.p", "eres:tgt", "[[g(f(a))]|_] for tgt-question"),
        ("ins-question.p", "eres:ins3", "[[h(f(f(a)))]|_] for ins-question"),
    ];
    for (file, strategy, want) in cases {
        let out = run(&["--answers", "-s", strategy], file);
        let want = format!("% SZS answers Tuple {want}");
        assert_eq!(answer(&out), Some(want.as_str()), "{file} with {strategy}:\n{out}");
    }
    // what the epsilon symbols of an answer stand for
    let out = run(&["--answers", "-s", "unit:neg", "--no-proof"], "question.p");
    assert!(out.contains("\n% eps2 = @+[X0] : ~ ~ p(X0)\n"), "{out}");
    // a term that eres:tgt or eres:insN named is in the answer, not its
    // name, which is in the witness of the proof: no epsilon symbol to
    // explain
    for (file, strategy, witness) in
        [("tgt-question.p", "eres:tgt", "((p(g(eps"), ("ins-question.p", "eres:ins3", "(p(h(eps")]
    {
        let out = run(&["--answers", "-s", strategy], file);
        assert!(out.contains(witness), "{file}:\n{out}");
        let out = run(&["--answers", "-s", strategy, "--no-proof"], file);
        assert!(!out.contains("eps"), "{file}:\n{out}");
    }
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
    // nor when the axioms alone are contradictory: they imply every answer;
    // whichever strategy proves it, also with a proof that has no witness
    for strategy in [&[][..], &["-s", "fifo"], &["-s", "cost"], &["-s", "eres"], &["-s", "unit:neg"]] {
        let options = [&["--answers", "--no-proof", "-v"], strategy].concat();
        let out = run(&options, "question-contradictory.p");
        assert_eq!(answer(&out), None, "{strategy:?}:\n{out}");
        assert!(out.contains("% no answer: the axioms alone are contradictory"), "{strategy:?}:\n{out}");
    }
}

/// With eres:tgt, the closed terms of the goal get names, epsilon terms
/// `eps x. x = t` that are constants; with eres:insN, the heavy closed
/// sides of the inequations of the input. A proof that uses a name has
/// its choice axiom, `(? [X0] : X0 = t) => name = t` with `t` whole, which
/// introduces the name without arguments, and its critical formula at
/// `t`. In tgt-eps.p a named term holds an epsilon term.
#[test]
fn names() {
    let proof = |file: &str, strategy: &str, named: usize| {
        let out = run(&["-v", "-s", strategy], file);
        assert!(out.contains(&format!(" named: {named}, unnamed: 0 ")), "{out}");
        let mut found = 0;
        for line in out.lines() {
            let Some((_, rest)) = line.split_once(",plain,((? [X0] : (X0 = ") else { continue };
            let (t, rest) = rest.split_once(")) => (").expect("no choice axiom");
            let (name, rest) = rest.split_once(" = ").expect("no equation");
            let skolem = format!("new_symbols(skolem,[{name}]),skolemize(Y,{name})],[");
            assert!(rest.starts_with(&format!("{t})),inference(skolemize,[status(esa),{skolem}")), "{line}");
            let critical = format!(",plain,(({t} = {t}) => ({name} = {t})),inference(critical_instance,");
            assert!(out.contains(&critical), "{name}:\n{out}");
            found += 1;
        }
        assert!(found > 0, "{out}");
        out
    };
    proof("tgt.p", "eres:tgt", 4);
    let out = proof("tgt-eps.p", "eres:tgt", 3);
    assert!(out.lines().any(|l| l.contains(",definition,t0 = f(eps") && l.contains("(g(c)))")), "{out}");
    // the side f(f(a)) of ins.p; in tgt.p the left side of the goal, once
    // with tgt; in tgt-eps.p the left side, whole, with its epsilon term
    proof("ins.p", "eres:ins3", 1);
    proof("tgt.p", "eres:tgt:ins3", 4);
    let out = proof("tgt-eps.p", "eres:ins3", 1);
    assert!(out.lines().any(|l| l.contains(",definition,t0 = g(f(eps") && l.contains("(g(c))))")), "{out}");
}

/// With --proof-graph, the proof is also printed as a DOT graph, after
/// it: the last record, `$false`, has an edge from each of its parents,
/// and a leaf of the theory of equality is labelled with the theory.
#[test]
fn graph() {
    let out = run(&["--proof-graph"], "drinker.p");
    let end = out.find("% SZS output end Proof").expect("no proof");
    let last = out[..end].lines().rfind(|l| l.contains(",$false,")).expect("no $false");
    let name = last.strip_prefix("fof(").and_then(|r| r.split(',').next()).unwrap();
    let open = last.rfind('[').unwrap();
    let parents: Vec<&str> = last[open + 1..last.rfind(']').unwrap()].split(',').collect();
    assert!(parents.len() > 1, "{last}");
    let graph = &out[end..];
    assert!(graph.contains("\ndigraph proof {\n"), "{out}");
    for p in parents {
        assert!(graph.contains(&format!("\n  \"{p}\" -> \"{name}\";\n")), "{p} -> {name}:\n{out}");
    }
    // not without the option
    assert!(!run(&[], "drinker.p").contains("digraph"));
    // a leaf of the theory of equality says so
    let out = run(&["--proof-graph", "-s", "eres:axioms"], "equality.p");
    assert!(out.contains("\\ntheory(equality)\"];"), "{out}");
}

/// An annotated formula of a proof.
struct Record {
    name: String,
    role: String,
    formula: String,
    source: String,
    /// Those of an inference.
    parents: Vec<String>,
}

/// The annotated formulas of the proof in an output, one per line.
fn records(out: &str) -> Vec<Record> {
    let start = out.find("% SZS output start Proof").expect("no proof");
    let end = out.find("% SZS output end Proof").expect("no end of the proof");
    let mut recs = Vec::new();
    for l in out[start..end].lines() {
        let Some(r) = l.strip_prefix("fof(").and_then(|r| r.strip_suffix(").")) else { continue };
        let mut fields = r.splitn(3, ',');
        let (name, role, rest) = (fields.next().unwrap(), fields.next().unwrap(), fields.next().unwrap());
        let at = [",inference(", ",introduced(", ",file("].iter().find_map(|s| rest.rfind(s)).expect(l);
        let (formula, source) = (&rest[..at], &rest[at + 1..]);
        let parents = match source.strip_prefix("inference(") {
            Some(s) => {
                let list = &s[s.rfind('[').unwrap() + 1..s.rfind(']').unwrap()];
                list.split(',').filter(|p| !p.is_empty()).map(String::from).collect()
            }
            None => Vec::new(),
        };
        recs.push(Record {
            name: name.into(),
            role: role.into(),
            formula: formula.into(),
            source: source.into(),
            parents,
        });
    }
    recs
}

/// A step of a proof lists the formulas it uses and no other, as CASC
/// asks. A name is a constant like any other: a step lists its definition
/// only where it reads the term behind the name. In parents.p (the
/// formulas that the proof of SEU140+2 uses), `t0` names the epsilon term
/// of a variable of the conjecture and `t1` an intersection. The
/// translation of the conjecture needs `t0`, which the choice axiom of the
/// variable writes out; two critical formulas need `t1`, where the body of
/// their type has an intersection; the others have the names where their
/// bodies have variables, and the equality lemma holds by congruence on
/// the names. A quantifier whose variable does not occur needs no choice
/// axiom (vacuous.p).
#[test]
fn parents() {
    let out = run(&["-s", "eres"], "parents.p");
    let recs = records(&out);
    let def = |rhs: &str| {
        let d = recs.iter().find(|r| r.role == "definition" && r.formula.starts_with(rhs));
        d.unwrap_or_else(|| panic!("no definition {rhs}:\n{out}")).name.clone()
    };
    let rule = |r: &Record| r.source.split(['(', ',']).nth(1).unwrap_or("").to_string();
    let users = |d: &str| -> Vec<String> {
        recs.iter().filter(|r| r.parents.iter().any(|p| p == d)).map(rule).collect()
    };
    let (t0, t1) = (def("t0 = eps"), def("t1 = intersection("));
    assert_eq!(users(&t0), ["epsilon_translation"], "{out}");
    assert_eq!(users(&t1), ["critical_instance", "critical_instance"], "{out}");
    let definitions = recs.iter().filter(|r| r.role == "definition").count();
    let listed: usize =
        recs.iter().map(|r| r.parents.iter().filter(|p| **p == t0 || **p == t1).count()).sum();
    assert_eq!((definitions, listed), (2, 3), "{out}");
    // the critical formula at the witness t1 needs only its choice axiom
    let at_t1 = recs.iter().find(|r| r.formula.starts_with("(~ (subset(t1,empty) => (t1 = empty)) => "));
    assert_eq!(at_t1.map(|r| r.parents.len()), Some(1), "{out}");
    let lemma = recs.iter().find(|r| r.formula.starts_with("(subset(t1,empty) | "));
    assert_eq!(lemma.map(|r| r.source.as_str()), Some("introduced(theory,[theory(equality)],[])"), "{out}");
    let out = run(&["-s", "eres"], "vacuous.p");
    let recs = records(&out);
    let a1 = recs
        .iter()
        .find(|r| r.source.starts_with("inference(epsilon_translation,") && r.formula.contains("p & "));
    assert_eq!(a1.map(|r| r.parents.clone()), Some(vec!["a1".to_string()]), "{out}");
}

/// A variable of universal force inside a quantifier of existential force
/// (`Z` in nested-force.p) does not take any term: the choice axiom of the
/// quantifier writes out its epsilon term. So the translation lists the
/// definition of every name it has.
#[test]
fn nested_force() {
    let out = run(&["-s", "eres"], "nested-force.p");
    let recs = records(&out);
    let tr = recs
        .iter()
        .find(|r| {
            r.source.starts_with("inference(epsilon_translation,")
                && r.parents.first().is_some_and(|p| p == "a")
        })
        .unwrap_or_else(|| panic!("no translation of a:\n{out}"));
    let mut names: Vec<&str> = tr
        .formula
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|w| w.len() > 1 && w.starts_with('t') && w[1..].bytes().all(|b| b.is_ascii_digit()))
        .collect();
    names.sort_unstable();
    names.dedup();
    assert!(!names.is_empty(), "{out}");
    for n in names {
        let d = recs.iter().find(|r| r.role == "definition" && r.formula.starts_with(&format!("{n} = ")));
        let d = d.unwrap_or_else(|| panic!("no definition of {n}:\n{out}"));
        assert!(tr.parents.contains(&d.name), "{n}:\n{out}");
    }
}

/// A formula valid in itself needs no parent. With the axioms of equality
/// (`cost:axioms` on equality-congruence.p), their instances and the
/// critical formulas of their quantifiers hold by congruence: they are
/// leaves of the theory of equality, and the axioms are not in the proof.
/// The one critical formula left is that of the axiom of the problem. In
/// eps-equality.p, a critical formula holds by congruence once a name is
/// its term: it is an equality lemma from the definition of the name.
#[test]
fn valid_steps() {
    let out = run(&["-s", "cost:axioms"], "equality-congruence.p");
    assert!(!out.contains("epic_equality_"), "{out}");
    let recs = records(&out);
    let theory = recs.iter().filter(|r| r.source == "introduced(theory,[theory(equality)],[])").count();
    assert!(theory > 2, "{out}");
    let critical: Vec<&Record> =
        recs.iter().filter(|r| r.source.starts_with("inference(critical_instance,")).collect();
    assert!(critical.iter().all(|r| r.formula.contains("f(f(")), "{out}");
    let out = run(&[], "eps-equality.p");
    let recs = records(&out);
    let lemmas: Vec<&Record> =
        recs.iter().filter(|r| r.source.starts_with("inference(equality_lemma,")).collect();
    assert!(!lemmas.is_empty(), "{out}");
    let definition = |p: &String| recs.iter().any(|d| d.name == *p && d.role == "definition");
    assert!(lemmas.iter().all(|r| r.parents.iter().all(definition)), "{out}");
}

/// Whether a formula is valid in itself is decided in a bounded number
/// of splits. An equivalence splits into two cases, each of which splits
/// both of its sides: the critical formulas of the chains of 28 and 26
/// equivalences of nested-equivalences.p would take about 40 s. The proof
/// prints at once.
#[test]
fn nested_equivalences() {
    let start = std::time::Instant::now();
    let out = run(&["-s", "fifo"], "nested-equivalences.p");
    assert!(out.contains("\n% SZS output end Proof for nested-equivalences\n"), "{out}");
    assert!(start.elapsed().as_secs() < 5, "{:?}", start.elapsed());
}

/// The names of a proof are unique, even when those of the problem are
/// not: in duplicate-names.p, two formulas are named `a`. The first keeps
/// its name, the second is numbered as the other records are, and the
/// source of each says which formula of the file it is. The step that uses
/// the second cites it by its new name.
#[test]
fn unique_names() {
    let out = run(&["-s", "eres"], "duplicate-names.p");
    let recs = records(&out);
    let mut names: Vec<&str> = recs.iter().map(|r| r.name.as_str()).collect();
    names.sort_unstable();
    let count = names.len();
    names.dedup();
    assert_eq!(names.len(), count, "{out}");
    let leaves: Vec<&Record> =
        recs.iter().filter(|r| r.source.starts_with("file(") && r.role == "axiom").collect();
    assert_eq!(leaves.len(), 2, "{out}");
    assert!(leaves.iter().all(|r| r.source.ends_with(",a)")), "{out}");
    assert_eq!(leaves[0].name, "a", "{out}");
    let second = &leaves[1].name;
    assert!(second.starts_with('f') && second[1..].bytes().all(|b| b.is_ascii_digit()), "{out}");
    let rule = recs.iter().find(|r| r.formula == "(p(eps0) => q(eps0))").expect(&out);
    assert_eq!(rule.parents, [second.clone()], "{out}");
}

/// With -v, the figures of the proof follow the statistics of the search.
#[test]
fn proof_line() {
    let out = run(&["-v", "-s", "eres"], "epr.p");
    let line = out.lines().find(|l| l.starts_with("% proof: ")).expect("no figures");
    let inputs = out.lines().position(|l| l.starts_with("% inputs: ")).expect("no inputs line");
    assert_eq!(out.lines().nth(inputs + 1), Some(line), "{out}");
    assert!(line.starts_with("% proof: inputs 6 of 6, critical formulas "), "{line}");
    // the proof was checked: its number of lemmas is given
    let rup = line.rsplit_once(", rup lemmas ").map(|(_, n)| n.parse::<usize>());
    assert!(matches!(rup, Some(Ok(_))), "{line}");
    // not without -v
    assert!(!run(&["-s", "eres"], "epr.p").contains("% proof: "));
}

/// --print-translation prints the formulas of the problem and their
/// translation, as a proof would, and stops: no status, no `$false`.
/// Each formula is translated, but a ground one without quantifiers,
/// which is its own translation (the four ground clauses of epr.p), even
/// one whose translation is valid in itself, which a proof prints as a
/// leaf (the five axioms of equality of equality-congruence.p).
#[test]
fn translation() {
    let cases = [("drinker.p", 1, 1), ("epr.p", 6, 2), ("equality-congruence.p", 3, 7)];
    for (file, formulas, translated) in cases {
        let out = run(&["--print-translation"], file);
        let name = file.trim_end_matches(".p");
        assert!(out.starts_with(&format!("% SZS output start ListOfFOF for {name}\n")), "{out}");
        assert!(out.ends_with(&format!("% SZS output end ListOfFOF for {name}\n")), "{out}");
        let leaves = out.lines().filter(|l| l.contains(",file(")).count();
        assert_eq!(leaves, formulas, "{out}");
        let steps = out.lines().filter(|l| l.contains("inference(epsilon_translation,")).count();
        assert_eq!(steps, translated, "{out}");
        assert!(!out.contains("$false") && !out.contains("SZS status"), "{out}");
    }
}

/// The schema of an epsilon term of the input is no formula of the
/// problem: a proof has it as a critical formula, and its leaves are the
/// formulas of the file. --print-translation shows the schemas so.
#[test]
fn schemas_of_epsilon_terms() {
    let out = run(&["-s", "eres", "-v"], "eps-schema.p");
    assert!(out.starts_with("% features:") && out.contains("\n% SZS status Unsatisfiable for eps-schema\n"));
    assert_eq!(out.lines().filter(|l| l.contains(",file(")).count(), 2, "{out}");
    assert!(!out.contains("epic_epsilon_schema"), "{out}");
    // of d = eps1 = eps x. p(x), at the epsilon term of the variable Y
    assert!(out.contains(",plain,(p(eps3(eps1)) => p(eps1)),inference(critical_instance,"), "{out}");
    assert!(out.contains("% The refutation uses 2 of the 2 input formulas and 2 of the 3 critical"), "{out}");
    assert!(out.contains("% inputs: kept 4 of 4, levels 1, goals 0, schemas of epsilon terms 2\n"), "{out}");
    let out = run(&["--print-translation"], "eps-schema.p");
    assert_eq!(out.lines().filter(|l| l.contains(",file(")).count(), 2, "{out}");
    assert_eq!(out.lines().filter(|l| l.contains("inference(critical_instance,")).count(), 2, "{out}");
    // the terms of a block of quantifiers in a body: too long to write
    let out = run(&["-s", "eres", "-v"], "eps-quantifier-body-block.p");
    assert!(out.contains("\n% SZS status Theorem for eps-quantifier-body-block\n"), "{out}");
    assert!(out.contains("goals 1, schemas of epsilon terms 5\n"), "{out}");
    // a term with five variables has its schema
    let out = run(&["-s", "eres", "-v"], "eps-variables.p");
    assert!(out.contains("\n% SZS status Unsatisfiable for eps-variables\n"), "{out}");
    assert!(out.contains("goals 0, schemas of epsilon terms 1\n"), "{out}");
    // one term up to the names of its variables has one schema
    let out = run(&["-s", "eres", "-v"], "eps-twice.p");
    assert!(out.contains("\n% SZS status Unsatisfiable for eps-twice\n"), "{out}");
    assert!(out.contains("goals 0, schemas of epsilon terms 1\n"), "{out}");
    // a term as the parameter of another, and a quantifier in a body:
    // two schemas each, critical formulas in the proof of every search
    for (file, leaves) in [("eps-parameter-nested.p", 4), ("eps-quantifier-body-iff.p", 3)] {
        for search in ["fifo", "cost", "eres"] {
            let out = run(&["-s", search, "-v"], file);
            assert!(out.contains("\n% SZS status Unsatisfiable for eps-"), "{file} {search}: {out}");
            assert_eq!(
                out.lines().filter(|l| l.contains(",file(")).count(),
                leaves,
                "{file} {search}: {out}"
            );
            assert!(
                out.contains(&format!("% The refutation uses {leaves} of the {leaves} input formulas")),
                "{out}"
            );
            assert!(out.contains("goals 0, schemas of epsilon terms 2\n"), "{file} {search}: {out}");
            // no other axiom than the formulas of the file
            assert_eq!(out.lines().filter(|l| l.contains(",axiom,")).count(), leaves, "{out}");
        }
        let out = run(&["--print-translation"], file);
        assert_eq!(out.lines().filter(|l| l.contains(",file(")).count(), leaves, "{out}");
        assert_eq!(out.lines().filter(|l| l.contains("inference(critical_instance,")).count(), 2, "{out}");
    }
    // no schema without epsilon terms in the input
    assert!(!run(&["-s", "eres", "-v"], "drinker.p").contains("schemas of epsilon terms"));
    // Closed instances of a term do not count towards the most terms with
    // a schema: 2001 of them, then eps-parameter.p, which needs the
    // critical formula of an instance of the term under its quantifier.
    let instances: String =
        (0..2001).map(|i| format!("fof(a{i}, axiom, p(@+[Y] : r(Y, c{i}))).\n")).collect();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let rest = std::fs::read_to_string(root.join("eps-parameter.p")).unwrap();
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("eps-many-instances.p");
    std::fs::write(&file, instances + &rest).unwrap();
    for search in ["fifo", "eres"] {
        let out = Command::new(env!("CARGO_BIN_EXE_epic"))
            .args(["-t", "20", "-v", "-s", search])
            .arg(&file)
            .output();
        let out = String::from_utf8_lossy(&out.expect("cannot run epic").stdout).into_owned();
        assert!(out.contains("\n% SZS status Unsatisfiable for eps-many-instances\n"), "{search}: {out}");
        assert!(out.contains("goals 0, schemas of epsilon terms 1\n"), "{search}: {out}");
    }
}

/// In a problem with epsilon terms of its own, eres and unit keep the
/// clauses that are huge as trees but small as dags: here those of a block
/// of alternating quantifiers in a formula that the proof does not need,
/// and of a wider block whose innermost epsilon term has 1.3 million
/// parameters. The proof is not printed: it writes the terms out, 37 MB
/// for the first one. --print-clauses, which writes the clauses out too,
/// still refuses such a problem.
#[test]
fn large_clauses_of_epsilon_terms() {
    for name in ["eps-unrelated-block", "eps-unrelated-block-wide"] {
        for search in ["eres", "unit"] {
            let out = run(&["-s", search, "-v", "--no-proof"], &format!("{name}.p"));
            assert!(out.contains(&format!("\n% SZS status Theorem for {name}\n")), "{name} {search}: {out}");
            assert!(out.contains(" checked yes("), "{name} {search}: {out}");
            assert!(
                out.contains(" kept_large: ") && !out.contains(" kept_large: 0,"),
                "{name} {search}: {out}"
            );
            assert!(out.contains(" large_inputs: 0,"), "{name} {search}: {out}");
        }
    }
    for file in ["eps-unrelated-block.p", "eps-quantifier-body-cycle.p"] {
        let out = run(&["--print-clauses"], file);
        assert_eq!(out, "% --print-clauses: not for this problem (a clause is too large)\n", "{file}");
    }
}

/// --print-clauses prints the clauses that eres starts from, and stops;
/// read back, they are refuted. Predicates that name subformulas are
/// renamed (TPTP reserves `$`). A problem with epsilon terms of its own has
/// the clauses of the schemas of these terms too, as choice axioms: read
/// back, its epsilon terms are function terms, and the clauses are still
/// refuted. Without schemas it has no such clauses.
#[test]
fn clauses() {
    let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let files = [
        ("epr.p", 6, 0),
        ("named-clauses.p", 35, 0),
        ("eps-critical.p", 3, 1),
        ("eps-parameter-nested.p", 6, 2),
        ("eps-quantifier-body-iff.p", 9, 5),
    ];
    for (file, count, choice) in files {
        let out = run(&["--print-clauses"], file);
        let name = file.trim_end_matches(".p");
        assert!(out.starts_with(&format!("% SZS output start ListOfCNF for {name}\n")), "{out}");
        assert!(out.ends_with(&format!("% SZS output end ListOfCNF for {name}\n")), "{out}");
        assert_eq!(out.lines().filter(|l| l.starts_with("cnf(")).count(), count, "{out}");
        let introduced = |l: &&str| l.ends_with(",introduced(theory,[theory(choice)],[])).");
        assert_eq!(out.lines().filter(introduced).count(), choice, "{out}");
        assert!(!out.contains('$') && !out.contains("SZS status"), "{out}");
        let cnf = tmp.join(format!("clauses-{file}"));
        std::fs::write(&cnf, &out).unwrap();
        let again = Command::new(env!("CARGO_BIN_EXE_epic"))
            .args(["-t", "20", "--no-proof", "-s", "eres"])
            .arg(&cnf)
            .output()
            .expect("cannot run epic");
        let again = String::from_utf8_lossy(&again.stdout);
        assert!(again.starts_with("% SZS status Unsatisfiable"), "{file}: {again}");
    }
    assert!(run(&["--print-clauses"], "named-clauses.p").contains(" | ~ def4(X0)),inference("));
    let out = run(&["--print-clauses"], "eps-parameter-nested.p");
    assert!(out.contains("\n% eps1(X1) = @+[X0] : q(X0,X1)\n% eps2(X1) = @+[X0] : r(X0,X1)\n"), "{out}");
    // too many epsilon terms for schemas: no schema at all, and no clauses
    let many: String = (0..2001).map(|i| format!("fof(a{i}, axiom, p(@+[X] : q(X, c{i}))).\n")).collect();
    let file = tmp.join("many-epsilon-terms.p");
    std::fs::write(&file, many + "fof(g, conjecture, ? [X] : p(X)).\n").unwrap();
    let epic = |options: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_epic")).args(options).arg(&file).output();
        String::from_utf8_lossy(&out.expect("cannot run epic").stdout).into_owned()
    };
    let out = epic(&["-t", "20", "--no-proof", "-s", "eres", "-v"]);
    assert!(out.contains("% SZS status Theorem for many-epsilon-terms\n"), "{out}");
    assert!(out.contains("goals 1, schemas of epsilon terms too many\n"), "{out}");
    assert_eq!(
        epic(&["--print-clauses"]),
        "% --print-clauses: not for this problem (its epsilon terms have no schemas)\n"
    );
}

/// --time-scale multiplies the times of the strategies of the list, and
/// changes nothing else: --print-strategies shows them. With 1 they are
/// as written. A scale that is not positive, or that takes a time out of
/// the range of a duration, is refused: nothing is printed.
#[test]
fn time_scale() {
    let list = |scale: &str| {
        run(&["--print-strategies", "-s", "eres@0.3,unit:neg,fifo@2", "--time-scale", scale], "epr.p")
    };
    assert_eq!(list("0.25"), "eres@0.075\nunit:neg\nfifo@0.5\n");
    assert_eq!(list("4"), "eres@1.2\nunit:neg\nfifo@8\n");
    assert_eq!(list("1"), "eres@0.3\nunit:neg\nfifo@2\n");
    for bad in ["0", "-2", "inf", "nan", "1e30", "1e-12"] {
        assert_eq!(list(bad), "", "{bad}");
    }
}

/// With several problems, each runs in a process of its own, in order,
/// with the same options; a last line counts the statuses. The problems
/// are given on the command line, or in a file of `--list`. A child
/// that only prints the problem has no status.
#[test]
fn batch() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let list = Path::new(env!("CARGO_TARGET_TMPDIR")).join("batch-list.txt");
    let (epr, drinker) = (root.join("epr.p"), root.join("drinker.p"));
    let text = format!("# two problems\n{}\n\n{}\n", epr.display(), drinker.display());
    std::fs::write(&list, text).unwrap();
    let mut given = Command::new(env!("CARGO_BIN_EXE_epic"));
    given.args(["-t", "5"]).args([&epr, &drinker]);
    let mut listed = Command::new(env!("CARGO_BIN_EXE_epic"));
    listed.args(["-t", "5", "--list"]).arg(&list);
    for mut command in [given, listed] {
        batch_output(command.output().expect("cannot run epic"));
    }
    // a child that stops without a status by design gets none and is not
    // counted; one that fails gets Error
    let out = Command::new(env!("CARGO_BIN_EXE_epic"))
        .args(["-t", "5", "--print-tptp"])
        .args([&epr, &drinker])
        .output()
        .expect("cannot run epic");
    assert!(out.status.success());
    let out = String::from_utf8_lossy(&out.stdout);
    assert!(!out.contains("% SZS status"), "{out}");
    let last = out.lines().last().unwrap_or("");
    // the number of problems and the time alone
    assert!(last.starts_with("% problems: 2, ") && last.ends_with(" s"), "{out}");
    assert_eq!(last.matches(", ").count(), 1, "{out}");
    let out = Command::new(env!("CARGO_BIN_EXE_epic"))
        .args(["-t", "5", "--print-clauses"])
        .args([&epr, &root.join("ho-cantor.p")])
        .output()
        .expect("cannot run epic");
    let out = String::from_utf8_lossy(&out.stdout);
    let statuses: Vec<&str> = out.lines().filter(|l| l.starts_with("% SZS status ")).collect();
    assert_eq!(statuses, ["% SZS status Error for ho-cantor"], "{out}");
    assert!(out.lines().last().unwrap_or("").starts_with("% problems: 2, Error 1, "), "{out}");
}

/// The output of epr.p and drinker.p run as a batch.
fn batch_output(out: std::process::Output) {
    assert!(out.status.success());
    let out = String::from_utf8_lossy(&out.stdout);
    let statuses: Vec<&str> = out.lines().filter(|l| l.starts_with("% SZS status ")).collect();
    assert_eq!(statuses, ["% SZS status Unsatisfiable for epr", "% SZS status Theorem for drinker"], "{out}");
    // each with its proof, checked
    assert_eq!(out.matches("checked by reverse unit propagation").count(), 2, "{out}");
    let last = out.lines().last().unwrap_or("");
    assert!(last.starts_with("% problems: 2, Unsatisfiable 1, Theorem 1, "), "{out}");
}

/// epic with these arguments and no problem of examples/: its exit code,
/// stdout and stderr.
fn bare(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_epic")).args(args).output().expect("cannot run epic");
    let text = |b: Vec<u8>| String::from_utf8_lossy(&b).into_owned();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

/// The help fits an 80x24 terminal with the command above it and the
/// prompt below: at most 22 lines of at most 80 columns, in ASCII. It
/// starts with the usage line and ends with the docs online.
#[test]
fn help() {
    let (code, out, err) = bare(&["--help"]);
    assert_eq!((code, err.as_str()), (Some(0), ""));
    assert_eq!(bare(&["-h"]), (code, out.clone(), err));
    assert!(out.is_ascii() && !out.contains('\t'), "{out}");
    assert!(out.lines().count() <= 22, "{} lines:\n{out}", out.lines().count());
    for line in out.lines() {
        assert!(line.len() <= 80 && !line.ends_with(' '), "{line:?}");
    }
    assert!(out.starts_with("usage: epic [options] FILE...\n"), "{out}");
    assert!(out.ends_with("Online: https://github.com/rsidhoum/epic/tree/main/docs\n"), "{out}");
}

/// A bad command line prints what is wrong and where the help is, on
/// stderr, nothing on stdout, and ends with code 2.
#[test]
fn bad_command_line() {
    let cases = [
        (&[][..], "no file"),
        (&["--bogus", "x.p"], "unknown option --bogus"),
        (&["-t", "soon", "x.p"], "-t: bad value soon"),
        (&["x.p", "-t"], "-t needs a value"),
        (&["-s", "eres:bogus", "x.p"], "unknown strategy eres:bogus"),
    ];
    for (args, message) in cases {
        let want = (Some(2), String::new(), format!("epic: {message}\ntry epic --help\n"));
        assert_eq!(bare(args), want, "{args:?}");
    }
}
