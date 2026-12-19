//! The tests that keep the documentation in step with the parsers. Every
//! setting that the strategy parser reads is in docs/strategies.md, and
//! every setting there is read. Every value that the parser reads after a
//! key (`gt=first`) is there, and every value written there is read by
//! some search. The tables of the queue criteria and classes, of the
//! literal selections and of the built-in schedule are what the parsers
//! and the schedule read, row by row; the first two also say which search
//! reads each row. Every option of the command line is in docs/usage.md,
//! and every option there, or in the help, is one. Every strategy that a
//! page or the help writes parses, and every page that they name or link
//! exists.
//!
//! What the parsers read is found by trying them on the words that the
//! sources quote: each of them matches the name of a setting, of a value
//! or of an option as such a word (`"nosel"`, `"q="`, `"--time"`), and
//! the number of a setting is one of `NUMBERS`. A setting matched in
//! another way is not found.

use crate::cli;
use crate::schedule;
use crate::strategy::{self, Strategy};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// A file of the repository.
fn read(path: &str) -> String {
    let full = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    std::fs::read_to_string(full).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// The pages, README.md and docs/*.md, by their paths.
fn pages() -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs");
    let mut paths = vec!["README.md".to_string()];
    for entry in std::fs::read_dir(dir).unwrap() {
        let name = entry.unwrap().file_name().into_string().unwrap();
        if name.ends_with(".md") {
            paths.push(format!("docs/{name}"));
        }
    }
    paths.sort();
    paths
        .into_iter()
        .map(|p| {
            let text = read(&p);
            (p, text)
        })
        .collect()
}

/// The lines of a page outside its code blocks.
fn prose(text: &str) -> Vec<&str> {
    let mut block = false;
    text.lines()
        .filter(|l| {
            block ^= l.starts_with("```");
            !block && !l.starts_with("```")
        })
        .collect()
}

/// The code spans of a line.
fn spans(line: &str) -> impl Iterator<Item = &str> {
    line.split('`').skip(1).step_by(2)
}

/// The cells of a row of a table; `\|` stays in its cell.
fn cells(row: &str) -> Vec<&str> {
    let mut cells = Vec::new();
    let mut start = 0;
    for (i, _) in row.match_indices('|') {
        if !row[..i].ends_with('\\') {
            cells.push(row[start..i].trim());
            start = i + 1;
        }
    }
    cells.push(row[start..].trim());
    // what is before the first `|` and after the last
    cells[1..cells.len() - 1].to_vec()
}

/// The tables of a page, outside its code blocks: per table, its rows
/// (the line of dashes left out), each as its cells.
fn tables(text: &str) -> Vec<Vec<Vec<&str>>> {
    let mut tables: Vec<Vec<Vec<&str>>> = Vec::new();
    let mut within = false;
    for line in prose(text) {
        if !line.starts_with('|') {
            within = false;
            continue;
        }
        if !within {
            tables.push(Vec::new());
            within = true;
        }
        if !line.starts_with("|---") {
            tables.last_mut().unwrap().push(cells(line));
        }
    }
    tables
}

/// The table of docs/strategies.md whose first heading is `head`, its
/// heading row first.
fn table<'a>(text: &'a str, head: &str) -> Vec<Vec<&'a str>> {
    let found = tables(text).into_iter().find(|t| t.first().is_some_and(|r| r.first() == Some(&head)));
    found.unwrap_or_else(|| panic!("docs/strategies.md: no table {head}"))
}

/// Per row of the tables of a page, the code spans of its first cell:
/// what the row documents, as `eres:wN` or `--time SECONDS`.
fn heads(text: &str) -> Vec<Vec<&str>> {
    let rows = tables(text).into_iter().flatten();
    rows.map(|row| row.first().map_or(Vec::new(), |c| spans(c).collect())).collect()
}

/// The words that a text quotes, as `"nosel"`, `"s-"`, `"q="` or `"-V"`.
fn quoted(text: &str) -> BTreeSet<String> {
    let letter = |b: u8| b.is_ascii_alphanumeric() || b"_=+-".contains(&b);
    let mut words = BTreeSet::new();
    for (i, _) in text.match_indices('"') {
        let rest = &text[i + 1..];
        let n = rest.bytes().take_while(|&b| letter(b)).count();
        if n > 0 && rest.as_bytes().get(n) == Some(&b'"') {
            words.insert(rest[..n].to_string());
        }
    }
    words
}

/// The words that the sources quote, in every file of src/.
fn quoted_words() -> BTreeSet<String> {
    let mut words = BTreeSet::new();
    let mut dirs = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("src")];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|x| x == "rs") {
                words.extend(quoted(&std::fs::read_to_string(&path).unwrap()));
            }
        }
    }
    words
}

/// The searches: the quoted words that are strategies by themselves.
fn searches() -> Vec<String> {
    quoted_words().into_iter().filter(|w| Strategy::parse(w).is_some()).collect()
}

/// What the strategy parser reads: per search, the shapes of its
/// settings (`nosel`, `wN`, `s-N`, `q=`), and per search and key, the
/// values after the key.
struct Parsed {
    settings: BTreeSet<(String, String)>,
    values: BTreeMap<(String, String), BTreeSet<String>>,
}

/// The numbers tried after the name of a setting, or after a key.
const NUMBERS: [u32; 10] = [0, 1, 3, 10, 22, 500, 1000, 10000, 65536, u32::MAX];

/// Does the search read the value `v` after `key`: alone, after a sign
/// or a base (`prec=arity+goal`), as a criterion (`q=1age`) or a class
/// (`q=1w@neg`, `q=1w@lv1`)?
fn reads(search: &str, key: &str, v: &str) -> bool {
    let forms = [v.to_string(), format!("+{v}"), format!("arity+{v}"), format!("1{v}")];
    let classes = [format!("1w@{v}"), format!("1w@{v}1")];
    forms.iter().chain(&classes).any(|f| Strategy::parse(&format!("{search}:{key}{f}")).is_some())
}

fn parsed() -> Parsed {
    let words = quoted_words();
    let values: Vec<&String> =
        words.iter().filter(|v| v.starts_with(|c: char| c.is_ascii_lowercase())).collect();
    let mut parsed = Parsed { settings: BTreeSet::new(), values: BTreeMap::new() };
    for base in searches() {
        let takes = |s: &str| Strategy::parse(&format!("{base}:{s}")).is_some();
        let numbered = |name: &str| NUMBERS.iter().any(|n| takes(&format!("{name}{n}")));
        for w in &words {
            if let Some(eq) = w.find('=') {
                let key = &w[..=eq];
                for v in values.iter().filter(|v| reads(&base, key, v)) {
                    parsed.values.entry((base.clone(), key.to_string())).or_default().insert(v.to_string());
                }
                if takes(w) || numbered(key) || parsed.values.contains_key(&(base.clone(), key.to_string())) {
                    parsed.settings.insert((base.clone(), key.to_string()));
                }
                continue;
            }
            // the number of a setting starts at its first digit (`setting`)
            let name = &w[..w.find(|c: char| c.is_ascii_digit()).unwrap_or(w.len())];
            if name.is_empty() {
                continue;
            }
            if takes(name) {
                parsed.settings.insert((base.clone(), name.to_string()));
            }
            if numbered(name) {
                parsed.settings.insert((base.clone(), format!("{name}N")));
            }
        }
    }
    parsed
}

/// The settings of docs/strategies.md: the code spans with a colon in the
/// first cell of a row, as (search or `NAME`, shape): `eres:wN` is
/// (`eres`, `wN`), `fifo:q=PLAN` is (`fifo`, `q=`).
fn documented() -> BTreeSet<(String, String)> {
    let searches = searches();
    let mut out = BTreeSet::new();
    for head in heads(&read("docs/strategies.md")).into_iter().flatten() {
        let Some((base, setting)) = head.split_once(':') else { continue };
        assert!(
            base == "NAME" || searches.iter().any(|s| s == base),
            "docs/strategies.md: {head} names no search"
        );
        let shape = setting.find('=').map_or(setting, |i| &setting[..=i]);
        out.insert((base.to_string(), shape.to_string()));
    }
    out
}

/// Every setting that the parser reads is in docs/strategies.md, for its
/// search or for `NAME`, any search.
#[test]
fn the_docs_have_every_setting() {
    let docs = documented();
    let has = |base: &str, shape: &str| {
        ["NAME", base].iter().any(|b| docs.contains(&(b.to_string(), shape.to_string())))
    };
    let missing: Vec<String> = parsed()
        .settings
        .into_iter()
        .filter(|(base, shape)| !has(base, shape))
        .map(|(base, shape)| format!("{base}:{shape}"))
        .collect();
    assert!(missing.is_empty(), "read, but not in docs/strategies.md: {missing:?}");
}

/// Every setting of docs/strategies.md is in a strategy of
/// `every_setting`, with its own search (any one for `NAME`): the round
/// trip of that test reads it.
#[test]
fn every_documented_setting_is_tested() {
    let all = strategy::tests::every_setting();
    let uses = |base: &str, shape: &str, s: &str| {
        // a time comes after the last `@`, which may also mark a class
        let s = match s.rsplit_once('@') {
            Some((body, t)) if t.bytes().all(|b| b.is_ascii_digit() || b == b'.') => body,
            _ => s,
        };
        let mut parts = s.split(':');
        let search = parts.next().unwrap_or("");
        (base == "NAME" || search == base)
            && parts.any(|x| match shape.strip_suffix('N') {
                _ if shape.ends_with('=') => x.starts_with(shape),
                Some(name) => x
                    .strip_prefix(name)
                    .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())),
                None => x == shape,
            })
    };
    let missing: Vec<String> = documented()
        .into_iter()
        .filter(|(base, shape)| !all.iter().any(|s| uses(base, shape, s)))
        .map(|(base, shape)| format!("{base}:{shape}"))
        .collect();
    assert!(missing.is_empty(), "in docs/strategies.md, but in no strategy of every_setting: {missing:?}");
}

/// The first cells of the rows of a table of docs/strategies.md, its
/// heading row left out: what the rows document.
fn firsts<'a>(text: &'a str, head: &str) -> Vec<&'a str> {
    table(text, head)[1..].iter().flat_map(|row| spans(row[0])).collect()
}

/// The values that the parser reads after a key (`gt=cmax`,
/// `prec=rare+goal`) are code spans of docs/strategies.md: alone, after
/// `=`, or as a placeholder (`lvK`); those of `q=` are the first cells of
/// the table of criteria or of classes. The literal selections that
/// `eres:sN` reads are the rows of their table.
#[test]
fn the_docs_have_every_value() {
    let text = read("docs/strategies.md");
    let lines = prose(&text);
    let written: Vec<&str> = lines.iter().flat_map(|l| spans(l)).collect();
    let queues: Vec<&str> = ["Criterion", "Class"].iter().flat_map(|h| firsts(&text, h)).collect();
    let named = |spans: &[&str], v: &str| {
        let stem = v.trim_end_matches(|c: char| c.is_ascii_digit());
        spans.iter().any(|s| {
            s.strip_suffix(v).is_some_and(|r| r.is_empty() || r.ends_with('='))
                || s.strip_prefix(stem)
                    .is_some_and(|r| !r.is_empty() && r.bytes().all(|b| b.is_ascii_uppercase()))
        })
    };
    let mut missing = BTreeSet::new();
    for ((_, key), values) in parsed().values {
        let spans = if key == "q=" { &queues } else { &written };
        missing.extend(values.into_iter().filter(|v| !named(spans, v)).map(|v| format!("{key}{v}")));
    }
    assert!(missing.is_empty(), "read, but not in docs/strategies.md: {missing:?}");
    let table: BTreeSet<String> = firsts(&text, "N").into_iter().map(String::from).collect();
    let read: BTreeSet<String> = (0..=2000)
        .filter(|n| Strategy::parse(&format!("eres:s{n}")).is_some())
        .map(|n| n.to_string())
        .collect();
    assert_eq!(table, read, "docs/strategies.md: the literal selections");
}

/// Every value that a row of a setting with a key writes in code, as
/// `first` in the row of `fifo:gt=G`, is read after that key by some
/// search (the tables of criteria and classes say which). Every setting
/// with its value that a page writes, as `kw=rare`, is read by some
/// search.
#[test]
fn the_values_written_are_read() {
    let searches = searches();
    let text = read("docs/strategies.md");
    for row in tables(&text).into_iter().flatten() {
        let key = |head: &str| Some(head.split_once(':')?.1.split_once('=')?.0.to_string() + "=");
        let Some(key) = row.first().and_then(|c| spans(c).find_map(key)) else { continue };
        let word = |w: &&str| {
            w.starts_with(|c: char| c.is_ascii_lowercase())
                && w.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        };
        for v in row[1..].iter().flat_map(|c| spans(c)).filter(word) {
            assert!(searches.iter().any(|s| reads(s, &key, v)), "docs/strategies.md: {key}{v} is not read");
        }
    }
    let keys: BTreeSet<String> = parsed().settings.into_iter().map(|(_, shape)| shape).collect();
    for (path, text) in pages() {
        for w in prose(&text).into_iter().flat_map(spans) {
            let template = w.contains(|c: char| c.is_ascii_uppercase() || c == ':') || w.ends_with('=');
            let key = w.find('=').map(|eq| &w[..=eq]);
            if template || !key.is_some_and(|k| keys.contains(k)) {
                continue;
            }
            let read = searches.iter().any(|s| Strategy::parse(&format!("{s}:{w}")).is_some());
            assert!(read, "{path}: {w} is read by no search");
        }
    }
}

/// The tables of criteria and classes of docs/strategies.md say which
/// search reads which: a row is read by the searches of the columns that
/// say yes, and by them only, as `q=1C` for a criterion and `q=1w@C/1age`
/// for a class (`lvK` as `lv1`).
#[test]
fn the_queue_tables_are_exact() {
    let text = read("docs/strategies.md");
    for (head, plan) in [("Criterion", "q=1{}"), ("Class", "q=1w@{}/1age")] {
        let table = table(&text, head);
        let columns: Vec<Vec<&str>> = table[0][2..].iter().map(|c| spans(c).collect()).collect();
        assert!(columns.iter().all(|c| !c.is_empty()), "docs/strategies.md: the columns of {head}");
        for row in table[1..].iter().filter(|row| spans(row[0]).next().is_some()) {
            assert_eq!(row.len(), table[0].len(), "docs/strategies.md: {head} {row:?}");
            assert!(row.contains(&"yes"), "docs/strategies.md: {head} {row:?} is read by no search");
            for name in spans(row[0]) {
                let strategy = |s: &str| format!("{s}:{}", plan.replace("{}", &name.replace('K', "1")));
                for (searches, cell) in columns.iter().zip(&row[2..]) {
                    for s in searches {
                        let read = Strategy::parse(&strategy(s)).is_some();
                        assert_eq!(read, *cell == "yes", "docs/strategies.md: {head} {name}, {s}");
                    }
                }
            }
        }
    }
}

/// The table of the built-in schedule in docs/strategies.md is that
/// schedule: its rules in order, each with its pattern and its
/// strategies. The page also gives the lists of `models`.
#[test]
fn the_schedule_is_documented() {
    let text = read("docs/strategies.md");
    let rows: Vec<(String, String)> = table(&text, "Pattern")[1..]
        .iter()
        .map(|row| (spans(row[0]).collect(), spans(row[row.len() - 1]).collect()))
        .collect();
    let rules: Vec<(String, String)> =
        schedule::builtin().into_iter().map(|(pattern, list)| (pattern, list.join(","))).collect();
    assert_eq!(rows, rules, "docs/strategies.md: the built-in schedule");
    let models = |class: &str| match schedule::models(class) {
        [] => "none".to_string(),
        list => format!("`{}`", list.join(",")),
    };
    assert_eq!(models("FUUPEGS"), models("FUUSEGS"));
    let lists = format!(
        "{} (with equality: {}; {} for higher-order problems)",
        models("FUUNEGS"),
        models("FUUSEGS"),
        models("HUUNEGS")
    );
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(flat.contains(&lists), "docs/strategies.md: no {lists}");
}

/// Is it an option? Its value, if it needs one, is "1".
fn is_option(arg: &str) -> bool {
    let args = [arg, "1", "x.p"].map(String::from);
    !matches!(cli::parse(args.into_iter()), Err(e) if e.starts_with("unknown option"))
}

/// Does the option need a value?
fn needs_value(option: &str) -> bool {
    matches!(cli::parse(std::iter::once(option.to_string())), Err(e) if e.ends_with("needs a value"))
}

/// Every option that the command line reads, a word that src/cli.rs
/// quotes, is in docs/usage.md, with a placeholder (`--time SECONDS`)
/// exactly when it needs a value; every option there, and every option
/// that the help names, is one.
#[test]
fn the_docs_have_every_option() {
    let source = quoted(&read("src/cli.rs"));
    let options: Vec<&String> =
        source.iter().filter(|w| w.len() > 1 && w.starts_with('-') && is_option(w)).collect();
    let mut docs = BTreeMap::new();
    for head in heads(&read("docs/usage.md")).into_iter().flatten().filter(|h| h.starts_with('-')) {
        let mut words = head.split(' ');
        docs.insert(words.next().unwrap_or(head).to_string(), words.next().is_some());
    }
    for o in options {
        let placeholder =
            docs.get(o.as_str()).unwrap_or_else(|| panic!("{o} is read, but not in docs/usage.md"));
        assert_eq!(*placeholder, needs_value(o), "docs/usage.md: the placeholder of {o}");
    }
    for o in docs.keys() {
        assert!(is_option(o), "docs/usage.md: {o} is no option");
    }
    let help = cli::HELP.split(|c: char| !(c.is_ascii_alphanumeric() || c == '-'));
    for w in help.filter(|w| w.len() > 1 && w.starts_with('-')) {
        assert!(is_option(w), "the help names {w}, which is no option");
    }
}

/// Every strategy that a page or the help writes in code parses, as
/// `eres:nosel` or the list `eres,unit:neg:w48`, where `default` and
/// `models` name lists. Templates, with a capital (`eres:wN`) or ending
/// with `:` or `=` (`eres:q=`), are left out.
#[test]
fn the_strategies_written_parse() {
    let searches = searches();
    let strategy = |w: &str| {
        searches.iter().any(|s| w.strip_prefix(s.as_str()).is_some_and(|r| r.starts_with([':', '@', ','])))
    };
    let mut written: Vec<(String, String)> = Vec::new();
    for (path, text) in pages() {
        let mut block = false;
        for line in text.lines() {
            if line.starts_with("```") {
                block = !block;
                continue;
            }
            let code: Vec<&str> = if block { vec![line] } else { spans(line).collect() };
            written.extend(
                code.iter().flat_map(|c| c.split_whitespace()).map(|w| (path.clone(), w.to_string())),
            );
        }
    }
    let help = cli::HELP.split_whitespace().map(|w| w.trim_end_matches([';', '.', ')']));
    written.extend(help.map(|w| ("the help".to_string(), w.to_string())));
    let mut by_help = 0;
    for (path, word) in written {
        let template = word.contains(|c: char| c.is_ascii_uppercase()) || word.ends_with([':', '=']);
        if !strategy(&word) || template {
            continue;
        }
        for name in word.split(',').filter(|n| !n.is_empty()) {
            let ok = matches!(name, "default" | "models") || Strategy::parse(name).is_some();
            assert!(ok, "{path}: {name} is no strategy");
        }
        by_help += (path == "the help") as usize;
    }
    assert!(by_help > 0, "the help writes no strategy");
}

/// The anchor of a heading on GitHub: in lower case, without what is
/// neither a letter, a digit, a space, `-` nor `_`, spaces as `-`.
fn anchor(heading: &str) -> String {
    let text = heading.trim_start_matches('#').trim().to_lowercase();
    let kept = text.chars().filter(|c| c.is_alphanumeric() || matches!(c, ' ' | '-' | '_'));
    kept.map(|c| if c == ' ' { '-' } else { c }).collect()
}

/// Every link of a page to a file of the repository leads to it, and to
/// one of its headings after `#`; every page that a page or the help
/// names (`strategies.md`, `docs/usage.md`) exists; the README links
/// every page of docs/, and the help names each of them.
#[test]
fn the_pages_named_exist() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let pages = pages();
    let headings = |path: &str| -> Vec<String> {
        let page = pages.iter().find(|p| p.0 == path);
        page.map_or(Vec::new(), |p| {
            prose(&p.1).into_iter().filter(|l| l.starts_with('#')).map(anchor).collect()
        })
    };
    let docs: Vec<&str> = pages.iter().filter_map(|p| p.0.strip_prefix("docs/")).collect();
    let texts = pages.iter().map(|(p, t)| (p.as_str(), t.as_str())).chain([("the help", cli::HELP)]);
    for (path, text) in texts {
        let dir = Path::new(path).parent().unwrap_or(Path::new(""));
        for (i, _) in text.match_indices("](") {
            let rest = &text[i + 2..];
            let target = &rest[..rest.find(')').unwrap_or(rest.len())];
            if target.starts_with("http") {
                continue;
            }
            let (file, part) = target.split_once('#').unwrap_or((target, ""));
            let to = if file.is_empty() {
                path.to_string()
            } else {
                dir.join(file).to_string_lossy().into_owned()
            };
            assert!(root.join(&to).exists(), "{path}: {target} leads nowhere");
            assert!(
                part.is_empty() || headings(&to).iter().any(|h| h == part),
                "{path}: no heading {target}"
            );
        }
        let words = text.split(|c: char| c.is_whitespace() || "()[]`,;:\"".contains(c));
        for w in words.map(|w| w.split('#').next().unwrap_or(w).trim_end_matches('.')) {
            let Some(name) = w.strip_suffix(".md").map(|n| n.rsplit('/').next().unwrap_or(n)) else {
                continue;
            };
            let page = format!("{name}.md");
            assert!(page == "README.md" || docs.contains(&page.as_str()), "{path}: no page {w}");
        }
    }
    let readme = read("README.md");
    for page in &docs {
        assert!(readme.contains(&format!("](docs/{page})")), "README.md does not link docs/{page}");
        assert!(cli::HELP.contains(page), "the help does not name docs/{page}");
    }
}
