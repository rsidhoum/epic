//! The schedule: which strategies run on a problem, by its class (see
//! `features`). It is a table of rules, each a pattern of classes and a
//! list of strategies; the first rule whose pattern matches the class of
//! the problem gives the strategies. The built-in table gives every class
//! the list εpic always had: `HIGHER_ORDER` for higher-order problems,
//! `EQUALITY` for first-order problems with equality, `DEFAULT` for the
//! others. `--schedule FILE` puts the rules of a file before it: a table
//! meant to be filled from the results of benchmarks. The searches for
//! models also depend on the class (`models`).

use crate::strategy::{DEFAULT, EQUALITY, HIGHER_ORDER, MODELS, MODELS_EQUALITY, Strategy};
use std::path::Path;

/// A pattern of classes and the names of its strategies.
pub type Rule = (String, Vec<String>);

/// The built-in table, by the first letter of the class (higher-order)
/// and the fourth (equality).
pub fn builtin() -> Vec<Rule> {
    let rule =
        |pattern: &str, list: &[&str]| (pattern.to_string(), list.iter().map(|s| s.to_string()).collect());
    vec![rule("H*", &HIGHER_ORDER), rule("???S*", &EQUALITY), rule("???P*", &EQUALITY), rule("*", &DEFAULT)]
}

/// The searches for models that apply to a problem of this class, for
/// `models` in a list: none to a higher-order one, `fmb` alone with
/// equality.
pub fn models(class: &str) -> &'static [&'static str] {
    if matches("H*", class) {
        &[]
    } else if matches("???S*", class) || matches("???P*", class) {
        &MODELS_EQUALITY
    } else {
        &MODELS
    }
}

/// The rules of a file (see `parse`).
pub fn read(file: &Path) -> Result<Vec<Rule>, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    parse(&text).map_err(|e| format!("{}: {e}", file.display()))
}

/// Reads rules, one per line, as `CLASS-PATTERN: STRATEGY,STRATEGY,...`.
/// In a pattern `?` stands for any letter and `*` for any letters. Empty
/// lines and lines that start with `#` or `%` are comments.
pub fn parse(text: &str) -> Result<Vec<Rule>, String> {
    let mut rules = Vec::new();
    for (k, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with('%') {
            continue;
        }
        let at = |message: String| format!("line {}: {message}", k + 1);
        let Some((pattern, list)) = line.split_once(':') else {
            return Err(at("expected CLASS-PATTERN: STRATEGY,STRATEGY,...".into()));
        };
        let pattern = pattern.trim();
        if pattern.is_empty() || !pattern.chars().all(|c| c.is_ascii_uppercase() || c == '?' || c == '*') {
            return Err(at(format!("bad class pattern {pattern}")));
        }
        let names: Vec<String> = list.split(',').map(|name| name.trim().to_string()).collect();
        if let Some(name) = names.iter().find(|name| Strategy::parse(name).is_none()) {
            return Err(at(format!("unknown strategy {name}")));
        }
        rules.push((pattern.to_string(), names));
    }
    Ok(rules)
}

/// Does the pattern match the class?
pub fn matches(pattern: &str, class: &str) -> bool {
    fn bytes(p: &[u8], c: &[u8]) -> bool {
        match p.split_first() {
            None => c.is_empty(),
            Some((b'*', rest)) => (0..=c.len()).any(|i| bytes(rest, &c[i..])),
            Some((&x, rest)) => {
                c.split_first().is_some_and(|(&y, more)| (x == b'?' || x == y) && bytes(rest, more))
            }
        }
    }
    bytes(pattern.as_bytes(), class.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::features::Features;
    use crate::tptp;

    fn pick<'a>(rules: &'a [Rule], class: &str) -> &'a [String] {
        &rules.iter().find(|(pattern, _)| matches(pattern, class)).unwrap().1
    }

    #[test]
    fn patterns() {
        assert!(matches("*", "FGUNEGS"));
        assert!(matches("F??N*", "FGUNEGS"));
        assert!(matches("FGUNEGS", "FGUNEGS"));
        assert!(!matches("FGUNEG", "FGUNEGS"));
        assert!(matches("*S", "FGUNEGS"));
        assert!(!matches("H*", "FGUNEGS"));
        assert!(matches("F*N*S", "FGUNEGS"));
    }

    #[test]
    fn models_by_class() {
        assert_eq!(models("FGUNEGS"), ["fmb", "herbrand"]);
        assert_eq!(models("FGUSEGS"), ["fmb"]);
        assert_eq!(models("FGUPFNM"), ["fmb"]);
        assert!(models("HGUNEGS").is_empty());
    }

    #[test]
    fn a_table_is_read() {
        let rules = parse("# a comment\n\nFG??E*: eres, unit:neg\n% another\n*:fifo\n").unwrap();
        assert_eq!(rules.len(), 2);
        assert_eq!(pick(&rules, "FGUNEGS"), ["eres", "unit:neg"]);
        assert_eq!(pick(&rules, "FGUNFGS"), ["fifo"]);
        assert!(parse("FG*: eres:nothing").is_err());
        assert!(parse("fg*: eres").is_err());
        assert!(parse("eres").is_err());
    }

    /// On every example, the built-in table picks the list that εpic
    /// always picked: by the types of a higher-order problem, then by
    /// equality.
    #[test]
    fn the_built_in_table_picks_as_before() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
        let mut files: Vec<_> = std::fs::read_dir(&root).unwrap().map(|e| e.unwrap().path()).collect();
        files.extend(std::fs::read_dir(root.join("pelletier")).unwrap().map(|e| e.unwrap().path()));
        let rules = builtin();
        let mut count = 0;
        for file in files.iter().filter(|f| f.extension().is_some_and(|e| e == "p")) {
            let Ok((statements, sorts)) = crate::problem::load(file, None, false) else { continue };
            let class = Features::new(&statements, sorts.is_some()).class();
            let before: &[&str] = if sorts.is_some() {
                &HIGHER_ORDER
            } else if tptp::uses_equality(&statements) {
                &EQUALITY
            } else {
                &DEFAULT
            };
            assert_eq!(pick(&rules, &class), before, "{}", file.display());
            count += 1;
        }
        assert!(count > 50);
    }
}
