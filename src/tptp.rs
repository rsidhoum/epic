//! TPTP FOF/CNF parser, extended with epsilon terms.
//!
//! An epsilon term is written with TPTP's choice binder in term position:
//! `@+[X] : p(X)` (optionally parenthesised) denotes `eps X. p(X)`. Epsilon
//! terms may be nested and mixed with quantifiers.

use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone)]
pub enum PTerm {
    Var(String),
    App(String, Vec<PTerm>),
    Eps(String, Box<PForm>),
}

#[derive(Debug, Clone)]
pub enum PForm {
    True,
    False,
    Atom(String, Vec<PTerm>),
    Eq(PTerm, PTerm),
    Not(Box<PForm>),
    And(Vec<PForm>),
    Or(Vec<PForm>),
    Imp(Box<PForm>, Box<PForm>),
    Iff(Box<PForm>, Box<PForm>),
    Forall(Vec<String>, Box<PForm>),
    Exists(Vec<String>, Box<PForm>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    Axiom,
    Conjecture,
    NegatedConjecture,
}

#[derive(Debug, Clone)]
pub struct Statement {
    pub name: String,
    pub role: Role,
    pub form: PForm,
    /// What a TSTP proof cites: the role as written, whether the statement
    /// is a `cnf` clause, and the file it was read from.
    pub role_name: String,
    pub cnf: bool,
    pub file: Arc<str>,
    /// The parents of its source annotation, when that is an inference
    /// (`inference(rule, info, [parents])`): with `--cuts`, the cuts that a
    /// cut's stage uses.
    pub parents: Option<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Lower(String),
    Upper(String),
    Sym(&'static str),
    Eof,
}

struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
    file: String,
}

const SYMS: [&str; 22] = [
    "<=>", "<~>", "=>", "<=", "~|", "~&", "!=", "@+", "(", ")", "[", "]", ",", ".", ":", "~", "&", "|", "!",
    "?", "=", "@",
];

impl<'a> Lexer<'a> {
    fn err<T>(&self, msg: &str) -> Result<T, String> {
        let line = self.src[..self.pos.min(self.src.len())].iter().filter(|&&c| c == b'\n').count() + 1;
        Err(format!("{}:{}: {}", self.file, line, msg))
    }

    fn skip_ws(&mut self) -> Result<(), String> {
        loop {
            while self.pos < self.src.len() && self.src[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
            if self.pos >= self.src.len() {
                return Ok(());
            }
            if self.src[self.pos] == b'%' {
                while self.pos < self.src.len() && self.src[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else if self.src[self.pos..].starts_with(b"/*") {
                match self.src[self.pos..].windows(2).position(|w| w == b"*/") {
                    Some(i) => self.pos += i + 2,
                    None => return self.err("unterminated comment"),
                }
            } else {
                return Ok(());
            }
        }
    }

    fn next(&mut self) -> Result<Tok, String> {
        self.skip_ws()?;
        if self.pos >= self.src.len() {
            return Ok(Tok::Eof);
        }
        let c = self.src[self.pos];
        let start = self.pos;
        if c.is_ascii_alphanumeric() || c == b'_' || c == b'$' {
            // words, numbers (kept as constants), $-words
            while self.pos < self.src.len() {
                let d = self.src[self.pos];
                if d.is_ascii_alphanumeric() || d == b'_' || d == b'$' {
                    self.pos += 1;
                } else if (d == b'.' || d == b'/')
                    && c.is_ascii_digit()
                    && self.pos + 1 < self.src.len()
                    && self.src[self.pos + 1].is_ascii_digit()
                {
                    self.pos += 1; // 1.5 or 1/2
                } else {
                    break;
                }
            }
            let w = String::from_utf8_lossy(&self.src[start..self.pos]).into_owned();
            return Ok(if c.is_ascii_uppercase() || c == b'_' { Tok::Upper(w) } else { Tok::Lower(w) });
        }
        if c == b'\'' || c == b'"' {
            self.pos += 1;
            let mut s = Vec::new();
            loop {
                if self.pos >= self.src.len() {
                    return self.err("unterminated quoted name");
                }
                let d = self.src[self.pos];
                if d == b'\\' && self.pos + 1 < self.src.len() {
                    s.push(self.src[self.pos + 1]);
                    self.pos += 2;
                } else if d == c {
                    self.pos += 1;
                    break;
                } else {
                    s.push(d);
                    self.pos += 1;
                }
            }
            let inner = String::from_utf8_lossy(&s).into_owned();
            // 'p' and p are the same symbol; anything else keeps its quotes
            let plain = !inner.is_empty()
                && inner.as_bytes()[0].is_ascii_lowercase()
                && inner.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
            return Ok(Tok::Lower(if c == b'\'' && plain {
                inner
            } else {
                format!("{}{}{}", c as char, inner, c as char)
            }));
        }
        if (c == b'-' || c == b'+') && self.pos + 1 < self.src.len() && self.src[self.pos + 1].is_ascii_digit() {
            self.pos += 1;
            while self.pos < self.src.len() && (self.src[self.pos].is_ascii_alphanumeric() || self.src[self.pos] == b'.') {
                self.pos += 1;
            }
            return Ok(Tok::Lower(String::from_utf8_lossy(&self.src[start..self.pos]).into_owned()));
        }
        for s in SYMS {
            if self.src[self.pos..].starts_with(s.as_bytes()) {
                self.pos += s.len();
                return Ok(Tok::Sym(s));
            }
        }
        self.err(&format!("unexpected character '{}'", c as char))
    }
}

struct Parser<'a> {
    lex: Lexer<'a>,
    tok: Tok,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, file: &str) -> Result<Self, String> {
        let mut lex = Lexer { src: src.as_bytes(), pos: 0, file: file.to_string() };
        let tok = lex.next()?;
        Ok(Parser { lex, tok })
    }

    fn bump(&mut self) -> Result<Tok, String> {
        let next = self.lex.next()?;
        Ok(std::mem::replace(&mut self.tok, next))
    }

    fn is(&self, s: &str) -> bool {
        matches!(&self.tok, Tok::Sym(t) if *t == s)
    }

    fn expect(&mut self, s: &str) -> Result<(), String> {
        if self.is(s) {
            self.bump()?;
            Ok(())
        } else {
            self.lex.err(&format!("expected '{}', found {:?}", s, self.tok))
        }
    }

    fn name(&mut self) -> Result<String, String> {
        match self.bump()? {
            Tok::Lower(s) | Tok::Upper(s) => Ok(s),
            t => self.lex.err(&format!("expected a name, found {:?}", t)),
        }
    }

    fn var_list(&mut self) -> Result<Vec<String>, String> {
        self.expect("[")?;
        let mut vars = Vec::new();
        loop {
            match self.bump()? {
                Tok::Upper(v) => vars.push(v),
                t => return self.lex.err(&format!("expected a variable, found {:?}", t)),
            }
            if self.is(":") {
                return self.lex.err("typed variables (TFF) are not supported");
            }
            if self.is(",") {
                self.bump()?;
            } else {
                break;
            }
        }
        self.expect("]")?;
        Ok(vars)
    }

    fn eps_term(&mut self) -> Result<PTerm, String> {
        self.expect("@+")?;
        let vars = self.var_list()?;
        if vars.len() != 1 {
            return self.lex.err("an epsilon term binds exactly one variable");
        }
        self.expect(":")?;
        let body = self.unit()?;
        Ok(PTerm::Eps(vars.into_iter().next().unwrap(), Box::new(body)))
    }

    fn term(&mut self) -> Result<PTerm, String> {
        if self.is("@+") {
            return self.eps_term();
        }
        if self.is("(") {
            self.bump()?;
            let t = self.term()?;
            self.expect(")")?;
            return Ok(t);
        }
        match self.bump()? {
            Tok::Upper(v) => Ok(PTerm::Var(v)),
            Tok::Lower(f) => {
                let mut args = Vec::new();
                if self.is("(") {
                    self.bump()?;
                    loop {
                        args.push(self.term()?);
                        if self.is(",") {
                            self.bump()?;
                        } else {
                            break;
                        }
                    }
                    self.expect(")")?;
                }
                Ok(PTerm::App(f, args))
            }
            t => self.lex.err(&format!("expected a term, found {:?}", t)),
        }
    }

    fn atom(&mut self) -> Result<PForm, String> {
        let t = self.term()?;
        if self.is("=") || self.is("!=") {
            let neg = self.is("!=");
            self.bump()?;
            let r = self.term()?;
            let eq = PForm::Eq(t, r);
            return Ok(if neg { PForm::Not(Box::new(eq)) } else { eq });
        }
        match t {
            PTerm::App(p, args) => {
                if p == "$true" {
                    Ok(PForm::True)
                } else if p == "$false" {
                    Ok(PForm::False)
                } else if p.starts_with('$') {
                    self.lex.err(&format!("interpreted symbol {} is not supported", p))
                } else {
                    Ok(PForm::Atom(p, args))
                }
            }
            _ => self.lex.err("expected an atom"),
        }
    }

    fn unit(&mut self) -> Result<PForm, String> {
        if self.is("~") {
            self.bump()?;
            return Ok(PForm::Not(Box::new(self.unit()?)));
        }
        if self.is("!") || self.is("?") {
            let forall = self.is("!");
            self.bump()?;
            let vars = self.var_list()?;
            self.expect(":")?;
            let body = Box::new(self.unit()?);
            return Ok(if forall { PForm::Forall(vars, body) } else { PForm::Exists(vars, body) });
        }
        if self.is("(") {
            // a parenthesised formula, unless it turns out to be a
            // parenthesised term starting an equation: not supported here
            self.bump()?;
            let f = self.formula()?;
            self.expect(")")?;
            return Ok(f);
        }
        self.atom()
    }

    /// `&` binds tighter than `|`, which binds tighter than the binary
    /// connectives (more lenient than TPTP, which demands parentheses).
    fn junction(&mut self, op: &str) -> Result<PForm, String> {
        let first = if op == "|" { self.junction("&")? } else { self.unit()? };
        if !self.is(op) {
            return Ok(first);
        }
        let mut xs = vec![first];
        while self.is(op) {
            self.bump()?;
            xs.push(if op == "|" { self.junction("&")? } else { self.unit()? });
        }
        Ok(if op == "&" { PForm::And(xs) } else { PForm::Or(xs) })
    }

    fn formula(&mut self) -> Result<PForm, String> {
        let first = self.junction("|")?;
        for op in ["<=>", "<~>", "=>", "<=", "~|", "~&"] {
            if self.is(op) {
                self.bump()?;
                let a = Box::new(first);
                let b = Box::new(self.formula()?);
                return Ok(match op {
                    "<=>" => PForm::Iff(a, b),
                    "<~>" => PForm::Not(Box::new(PForm::Iff(a, b))),
                    "=>" => PForm::Imp(a, b),
                    "<=" => PForm::Imp(b, a),
                    "~|" => PForm::Not(Box::new(PForm::Or(vec![*a, *b]))),
                    _ => PForm::Not(Box::new(PForm::And(vec![*a, *b]))),
                });
            }
        }
        Ok(first)
    }

    /// The parents of a source annotation `inference(rule, info, [parents])`
    /// (None for another source), up to the `,` of the useful info or the
    /// closing parenthesis of the statement. A parent is a name, maybe with
    /// details after a `:`; a nested inference is skipped.
    fn source(&mut self) -> Result<Option<Vec<String>>, String> {
        if self.tok != Tok::Lower("inference".to_string()) {
            self.skip_term()?;
            return Ok(None);
        }
        self.bump()?;
        self.expect("(")?;
        self.skip_term()?;
        self.expect(",")?;
        self.skip_term()?;
        self.expect(",")?;
        self.expect("[")?;
        let mut parents = Vec::new();
        while !self.is("]") {
            match self.bump()? {
                Tok::Lower(n) | Tok::Upper(n) => {
                    if self.is("(") {
                        self.skip_term()?;
                    } else {
                        parents.push(n);
                    }
                }
                t => return self.lex.err(&format!("expected a parent, found {:?}", t)),
            }
            if self.is(":") {
                self.bump()?;
                self.skip_term()?;
            }
            if self.is(",") {
                self.bump()?;
            }
        }
        self.expect("]")?;
        self.expect(")")?;
        Ok(Some(parents))
    }

    /// Skip one term of an annotation, up to the `,`, `)` or `]` after it.
    fn skip_term(&mut self) -> Result<(), String> {
        let mut depth = 0i32;
        loop {
            match &self.tok {
                Tok::Eof => return self.lex.err("unexpected end of file in annotations"),
                Tok::Sym("(") | Tok::Sym("[") => depth += 1,
                Tok::Sym(")") | Tok::Sym("]") => {
                    if depth == 0 {
                        return Ok(());
                    }
                    depth -= 1;
                }
                Tok::Sym(",") if depth == 0 => return Ok(()),
                _ => {}
            }
            self.bump()?;
        }
    }

    /// Skip optional annotations up to the closing parenthesis of a statement.
    fn skip_annotations(&mut self) -> Result<(), String> {
        let mut depth = 0i32;
        loop {
            match &self.tok {
                Tok::Eof => return self.lex.err("unexpected end of file in annotations"),
                Tok::Sym("(") | Tok::Sym("[") => depth += 1,
                Tok::Sym(")") | Tok::Sym("]") => {
                    if depth == 0 {
                        return Ok(());
                    }
                    depth -= 1;
                }
                _ => {}
            }
            self.bump()?;
        }
    }
}

pub struct Loader {
    pub root: Option<PathBuf>,
    seen: HashSet<PathBuf>,
    pub statements: Vec<Statement>,
}

impl Loader {
    pub fn new(root: Option<PathBuf>) -> Self {
        Loader { root, seen: HashSet::new(), statements: Vec::new() }
    }

    fn resolve(&self, from: &Path, inc: &str) -> Option<PathBuf> {
        let mut cands = Vec::new();
        if let Some(dir) = from.parent() {
            cands.push(dir.join(inc));
        }
        if let Some(r) = &self.root {
            cands.push(r.join(inc));
        }
        if let Ok(r) = std::env::var("TPTP") {
            cands.push(Path::new(&r).join(inc));
        }
        // walk up from the including file looking for a TPTP root
        let mut dir = from.parent();
        while let Some(d) = dir {
            cands.push(d.join(inc));
            dir = d.parent();
        }
        cands.into_iter().find(|p| p.is_file())
    }

    pub fn load(&mut self, path: &Path, select: Option<&HashSet<String>>) -> Result<(), String> {
        let canon = fs::canonicalize(path).map_err(|e| format!("{}: {}", path.display(), e))?;
        if select.is_none() && !self.seen.insert(canon.clone()) {
            return Ok(());
        }
        let src = fs::read_to_string(&canon).map_err(|e| format!("{}: {}", path.display(), e))?;
        let file: Arc<str> = path.display().to_string().into();
        let mut p = Parser::new(&src, &file)?;
        loop {
            let kind = match p.bump()? {
                Tok::Eof => return Ok(()),
                Tok::Lower(k) => k,
                t => return p.lex.err(&format!("expected a statement, found {:?}", t)),
            };
            p.expect("(")?;
            if kind == "include" {
                let file = p.name()?;
                let file = file.trim_matches('\'').to_string();
                let mut names: Option<HashSet<String>> = None;
                if p.is(",") {
                    p.bump()?;
                    p.expect("[")?;
                    let mut set = HashSet::new();
                    while !p.is("]") {
                        set.insert(p.name()?);
                        if p.is(",") {
                            p.bump()?;
                        }
                    }
                    p.expect("]")?;
                    names = Some(set);
                }
                p.expect(")")?;
                p.expect(".")?;
                let target = self
                    .resolve(&canon, &file)
                    .ok_or_else(|| format!("cannot find included file '{}'", file))?;
                self.load(&target, names.as_ref())?;
                continue;
            }
            if kind != "fof" && kind != "cnf" {
                return p.lex.err(&format!("unsupported statement kind '{}' (only fof and cnf)", kind));
            }
            let name = p.name()?;
            p.expect(",")?;
            let role = p.name()?;
            p.expect(",")?;
            let form = p.formula()?;
            let mut parents = None;
            if p.is(",") {
                p.bump()?;
                parents = p.source()?;
                if p.is(",") {
                    p.skip_annotations()?;
                }
            }
            p.expect(")")?;
            p.expect(".")?;
            if let Some(sel) = select {
                if !sel.contains(&name) {
                    continue;
                }
            }
            let role_name = role;
            let role = match role_name.as_str() {
                "conjecture" => Role::Conjecture,
                "negated_conjecture" => Role::NegatedConjecture,
                "axiom" | "hypothesis" | "definition" | "assumption" | "lemma" | "theorem" | "corollary"
                | "plain" => Role::Axiom,
                r => return p.lex.err(&format!("unsupported role '{}'", r)),
            };
            let cnf = kind == "cnf";
            self.statements.push(Statement { name, role, form, role_name, cnf, file: file.clone(), parents });
        }
    }
}

// ---- printing, fully parenthesized (used to hand problems to other provers)

fn show_pterm(t: &PTerm, out: &mut String) {
    match t {
        PTerm::Var(v) => out.push_str(v),
        PTerm::App(f, args) => {
            out.push_str(f);
            if !args.is_empty() {
                out.push('(');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    show_pterm(a, out);
                }
                out.push(')');
            }
        }
        PTerm::Eps(x, body) => {
            out.push_str("(@+[");
            out.push_str(x);
            out.push_str("] : ");
            show_pform(body, out);
            out.push(')');
        }
    }
}

fn show_pform(f: &PForm, out: &mut String) {
    match f {
        PForm::True => out.push_str("$true"),
        PForm::False => out.push_str("$false"),
        PForm::Atom(p, args) => show_pterm(&PTerm::App(p.clone(), args.clone()), out),
        PForm::Eq(a, b) => {
            out.push('(');
            show_pterm(a, out);
            out.push_str(" = ");
            show_pterm(b, out);
            out.push(')');
        }
        PForm::Not(a) => {
            out.push_str("(~ ");
            show_pform(a, out);
            out.push(')');
        }
        PForm::And(xs) | PForm::Or(xs) => {
            let (op, unit) = if matches!(f, PForm::And(_)) { (" & ", "$true") } else { (" | ", "$false") };
            if xs.is_empty() {
                out.push_str(unit);
                return;
            }
            out.push('(');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(op);
                }
                show_pform(x, out);
            }
            out.push(')');
        }
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            out.push('(');
            show_pform(a, out);
            out.push_str(if matches!(f, PForm::Imp(..)) { " => " } else { " <=> " });
            show_pform(b, out);
            out.push(')');
        }
        PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
            out.push_str(if matches!(f, PForm::Forall(..)) { "(! [" } else { "(? [" });
            out.push_str(&vs.join(","));
            out.push_str("] : ");
            show_pform(b, out);
            out.push(')');
        }
    }
}

fn pterm_vars(t: &PTerm, bound: &mut Vec<String>, out: &mut Vec<String>) {
    match t {
        PTerm::Var(v) => {
            if !bound.contains(v) && !out.contains(v) {
                out.push(v.clone());
            }
        }
        PTerm::App(_, args) => args.iter().for_each(|a| pterm_vars(a, bound, out)),
        PTerm::Eps(x, body) => {
            bound.push(x.clone());
            pform_vars(body, bound, out);
            bound.pop();
        }
    }
}

fn pform_vars(f: &PForm, bound: &mut Vec<String>, out: &mut Vec<String>) {
    match f {
        PForm::True | PForm::False => {}
        PForm::Atom(_, args) => args.iter().for_each(|a| pterm_vars(a, bound, out)),
        PForm::Eq(a, b) => {
            pterm_vars(a, bound, out);
            pterm_vars(b, bound, out);
        }
        PForm::Not(a) => pform_vars(a, bound, out),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| pform_vars(x, bound, out)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            pform_vars(a, bound, out);
            pform_vars(b, bound, out);
        }
        PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
            let n = bound.len();
            bound.extend(vs.iter().cloned());
            pform_vars(b, bound, out);
            bound.truncate(n);
        }
    }
}

/// A literal of a clause as `cnf` writes it, if it is one.
fn show_literal(f: &PForm, out: &mut String) -> bool {
    match f {
        PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => show_pform(f, out),
        PForm::Not(a) => match &**a {
            PForm::Atom(..) => {
                out.push_str("~ ");
                show_pform(a, out);
            }
            PForm::Eq(x, y) => {
                show_pterm(x, out);
                out.push_str(" != ");
                show_pterm(y, out);
            }
            _ => return false,
        },
        _ => return false,
    }
    true
}

fn literals<'f>(f: &'f PForm, out: &mut Vec<&'f PForm>) {
    match f {
        PForm::Or(xs) => xs.iter().for_each(|x| literals(x, out)),
        _ => out.push(f),
    }
}

/// The statement as it stands in its file, as a leaf of a TSTP derivation:
/// its language (`fof` or `cnf`), its formula and its `file()` source.
pub fn leaf(s: &Statement) -> (&'static str, String, String) {
    let mut lits = Vec::new();
    literals(&s.form, &mut lits);
    let mut clause = String::new();
    let is_clause = s.cnf
        && lits.iter().enumerate().all(|(i, l)| {
            if i > 0 {
                clause.push_str(" | ");
            }
            show_literal(l, &mut clause)
        });
    let body = if is_clause { format!("({})", clause) } else { show_formula(&s.form) };
    if &*s.file == EQUALITY_AXIOMS {
        return ("fof", body, "introduced(theory(equality),[])".into());
    }
    let file = s.file.replace('\\', "\\\\").replace('\'', "\\'");
    (if is_clause { "cnf" } else { "fof" }, body, format!("file('{}',{})", file, s.name))
}

/// A formula, fully parenthesized.
pub fn show_formula(f: &PForm) -> String {
    let mut out = String::new();
    show_pform(f, &mut out);
    out
}

/// The statement as a closed, fully parenthesized `fof`.
pub fn show_statement(s: &Statement) -> String {
    let mut fv = Vec::new();
    pform_vars(&s.form, &mut Vec::new(), &mut fv);
    let mut body = String::new();
    if fv.is_empty() {
        show_pform(&s.form, &mut body);
    } else {
        show_pform(&PForm::Forall(fv, Box::new(s.form.clone())), &mut body);
    }
    let role = match s.role {
        Role::Axiom => "axiom",
        Role::Conjecture => "conjecture",
        Role::NegatedConjecture => "negated_conjecture",
    };
    format!("fof({},{},{}).", s.name, role, body)
}

// ---- equality

/// The `file` of the equality axioms that epic adds: a proof cites them as
/// `introduced(theory(equality),[])`.
pub const EQUALITY_AXIOMS: &str = "equality axioms";

/// Does any statement use equality?
pub fn uses_equality(statements: &[Statement]) -> bool {
    fn term(t: &PTerm) -> bool {
        match t {
            PTerm::Var(_) => false,
            PTerm::App(_, args) => args.iter().any(term),
            PTerm::Eps(_, b) => form(b),
        }
    }
    fn form(f: &PForm) -> bool {
        match f {
            PForm::True | PForm::False => false,
            PForm::Eq(..) => true,
            PForm::Atom(_, args) => args.iter().any(term),
            PForm::Not(a) => form(a),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().any(form),
            PForm::Imp(a, b) | PForm::Iff(a, b) => form(a) || form(b),
            PForm::Forall(_, b) | PForm::Exists(_, b) => form(b),
        }
    }
    statements.iter().any(|s| form(&s.form))
}

/// Calls `g` on every term of `f`, subterms and the terms inside epsilon
/// terms included.
fn each_term(f: &PForm, g: &mut dyn FnMut(&PTerm)) {
    fn term(t: &PTerm, g: &mut dyn FnMut(&PTerm)) {
        g(t);
        match t {
            PTerm::Var(_) => {}
            PTerm::App(_, args) => args.iter().for_each(|a| term(a, g)),
            PTerm::Eps(_, b) => each_term(b, g),
        }
    }
    match f {
        PForm::True | PForm::False => {}
        PForm::Eq(a, b) => {
            term(a, g);
            term(b, g);
        }
        PForm::Atom(_, args) => args.iter().for_each(|a| term(a, g)),
        PForm::Not(a) => each_term(a, g),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| each_term(x, g)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            each_term(a, g);
            each_term(b, g);
        }
        PForm::Forall(_, b) | PForm::Exists(_, b) => each_term(b, g),
    }
}

/// Is `name` a number (the lexer keeps numbers as constants)?
fn is_number(name: &str) -> bool {
    let b = name.as_bytes();
    match b.first() {
        Some(c) if c.is_ascii_digit() => true,
        Some(b'-' | b'+') => b.get(1).is_some_and(|c| c.is_ascii_digit()),
        _ => false,
    }
}

/// Does a number occur as a term? TPTP interprets numbers as themselves
/// (`1 != 2` is implicit), and epic does not: arithmetic is out of scope.
/// Such a problem with equality may lack axioms, so `epr` must not call it
/// satisfiable.
pub fn has_numbers(statements: &[Statement]) -> bool {
    let mut found = false;
    for s in statements {
        each_term(&s.form, &mut |t| {
            if let PTerm::App(f, args) = t {
                found |= args.is_empty() && is_number(f);
            }
        });
    }
    found
}

/// The equality axioms for the symbols of `statements`, which then read
/// `=` as an ordinary predicate: reflexivity, symmetry, transitivity, and
/// congruence for every function and predicate symbol, one axiom per
/// argument position (narrow clauses are cheaper here than one wide one);
/// for each pair of distinct objects (`"Apple"`, interpreted as themselves
/// in TPTP), their inequality; and, for the epsilon terms of the input, the
/// epsilon-equality formulas (`eps_equality`).
pub fn equality_axioms(statements: &[Statement]) -> Vec<Statement> {
    use std::collections::BTreeMap;
    fn term(t: &PTerm, funs: &mut BTreeMap<String, usize>, preds: &mut BTreeMap<String, usize>) {
        match t {
            PTerm::Var(_) => {}
            PTerm::App(f, args) => {
                if !args.is_empty() {
                    funs.insert(f.clone(), args.len());
                }
                args.iter().for_each(|a| term(a, funs, preds));
            }
            PTerm::Eps(_, b) => form(b, funs, preds),
        }
    }
    fn form(f: &PForm, funs: &mut BTreeMap<String, usize>, preds: &mut BTreeMap<String, usize>) {
        match f {
            PForm::True | PForm::False => {}
            PForm::Eq(a, b) => {
                term(a, funs, preds);
                term(b, funs, preds);
            }
            PForm::Atom(p, args) => {
                if !args.is_empty() {
                    preds.insert(p.clone(), args.len());
                }
                args.iter().for_each(|a| term(a, funs, preds));
            }
            PForm::Not(a) => form(a, funs, preds),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| form(x, funs, preds)),
            PForm::Imp(a, b) | PForm::Iff(a, b) => {
                form(a, funs, preds);
                form(b, funs, preds);
            }
            PForm::Forall(_, b) | PForm::Exists(_, b) => form(b, funs, preds),
        }
    }
    let (mut funs, mut preds) = (BTreeMap::new(), BTreeMap::new());
    for s in statements {
        form(&s.form, &mut funs, &mut preds);
    }
    let v = |x: &str| PTerm::Var(x.to_string());
    let eq = |a: PTerm, b: PTerm| PForm::Eq(a, b);
    let all = |vs: &[String], b: PForm| PForm::Forall(vs.to_vec(), Box::new(b));
    let imp = |a: PForm, b: PForm| PForm::Imp(Box::new(a), Box::new(b));
    let names = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let mut out = vec![
        ("refl", all(&names(&["X"]), eq(v("X"), v("X")))),
        ("sym", all(&names(&["X", "Y"]), imp(eq(v("X"), v("Y")), eq(v("Y"), v("X"))))),
        (
            "trans",
            all(
                &names(&["X", "Y", "Z"]),
                imp(PForm::And(vec![eq(v("X"), v("Y")), eq(v("Y"), v("Z"))]), eq(v("X"), v("Z"))),
            ),
        ),
    ];
    // f(A1..X..An) = f(A1..Y..An), p(A1..X..An) => p(A1..Y..An)
    let position = |n: usize, i: usize, x: &str| -> (Vec<String>, Vec<PTerm>) {
        let mut vs = names(&["X", "Y"]);
        let args = (0..n)
            .map(|k| {
                if k == i {
                    v(x)
                } else {
                    vs.push(format!("A{}", k + 1));
                    v(&format!("A{}", k + 1))
                }
            })
            .collect();
        (vs, args)
    };
    for (f, &n) in &funs {
        for i in 0..n {
            let (vs, a) = position(n, i, "X");
            let (_, b) = position(n, i, "Y");
            let body = imp(eq(v("X"), v("Y")), eq(PTerm::App(f.clone(), a), PTerm::App(f.clone(), b)));
            out.push(("fun", all(&vs, body)));
        }
    }
    for (p, &n) in &preds {
        for i in 0..n {
            let (vs, a) = position(n, i, "X");
            let (_, b) = position(n, i, "Y");
            let body = imp(
                PForm::And(vec![eq(v("X"), v("Y")), PForm::Atom(p.clone(), a)]),
                PForm::Atom(p.clone(), b),
            );
            out.push(("pred", all(&vs, body)));
        }
    }
    // "Apple" != "Microsoft" is implicit in TPTP
    let mut distinct = std::collections::BTreeSet::new();
    for s in statements {
        each_term(&s.form, &mut |t| {
            if let PTerm::App(f, args) = t {
                if args.is_empty() && f.starts_with('"') {
                    distinct.insert(f.clone());
                }
            }
        });
    }
    let distinct: Vec<String> = distinct.into_iter().collect();
    for (i, a) in distinct.iter().enumerate() {
        for b in &distinct[i + 1..] {
            let ne = PForm::Not(Box::new(eq(PTerm::App(a.clone(), vec![]), PTerm::App(b.clone(), vec![]))));
            out.push(("distinct", ne));
        }
    }
    for f in eps_equality(statements) {
        out.push(("eps", f));
    }
    let file: Arc<str> = Arc::from(EQUALITY_AXIOMS);
    out.into_iter()
        .enumerate()
        .map(|(k, (kind, form))| Statement {
            name: format!("epic_equality_{}_{}", kind, k),
            role: Role::Axiom,
            form,
            role_name: "axiom".into(),
            cnf: false,
            file: file.clone(),
            parents: None,
        })
        .collect()
}

/// The epsilon-equality formulas for the epsilon terms of `statements`
/// (Miyamoto and Moser, The Epsilon Calculus with Equality and Herbrand
/// Complexity, 2019, Definition 4.4): `u = v => eps x A(x;u) = eps x
/// A(x;v)`, where `eps x A(x;a1..an)` is the term's epsilon matrix: each of
/// its maximal subterms without a variable that the term binds, one per
/// occurrence, becomes a parameter. One formula per parameter, as for a
/// function symbol (their Section 7.3), so that equals can be replaced by
/// equals inside epsilon terms: from `a = b`, `p(@+[X] : q(X,a))` gives
/// `p(@+[X] : q(X,b))`. Translation turns each into congruence for the
/// term's epsilon symbol. First-order input needs none (their Lemma 3.9:
/// critical formulas and the equality axioms prove what predicate logic
/// with equality proves), and has no epsilon terms to give any.
fn eps_equality(statements: &[Statement]) -> Vec<PForm> {
    use std::collections::{BTreeSet, HashSet};
    fn fv_t(t: &PTerm, out: &mut BTreeSet<String>) {
        match t {
            PTerm::Var(v) => {
                out.insert(v.clone());
            }
            PTerm::App(_, args) => args.iter().for_each(|a| fv_t(a, out)),
            PTerm::Eps(y, b) => {
                let mut s = BTreeSet::new();
                fv_f(b, &mut s);
                s.remove(y);
                out.extend(s);
            }
        }
    }
    fn fv_f(f: &PForm, out: &mut BTreeSet<String>) {
        match f {
            PForm::True | PForm::False => {}
            PForm::Eq(a, b) => {
                fv_t(a, out);
                fv_t(b, out);
            }
            PForm::Atom(_, args) => args.iter().for_each(|a| fv_t(a, out)),
            PForm::Not(a) => fv_f(a, out),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| fv_f(x, out)),
            PForm::Imp(a, b) | PForm::Iff(a, b) => {
                fv_f(a, out);
                fv_f(b, out);
            }
            PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
                let mut s = BTreeSet::new();
                fv_f(b, &mut s);
                vs.iter().for_each(|v| {
                    s.remove(v);
                });
                out.extend(s);
            }
        }
    }
    // the matrix: `bound` holds the variables bound inside the epsilon term
    // on the way down; a subterm free of them is a parameter
    fn abs_t(t: &PTerm, bound: &mut Vec<String>, n: &mut usize) -> PTerm {
        let mut fv = BTreeSet::new();
        fv_t(t, &mut fv);
        if !fv.iter().any(|v| bound.contains(v)) {
            *n += 1;
            return PTerm::Var(format!("EpsEq_A{}", n));
        }
        match t {
            PTerm::Var(v) => PTerm::Var(v.clone()),
            PTerm::App(f, args) => PTerm::App(f.clone(), args.iter().map(|a| abs_t(a, bound, n)).collect()),
            PTerm::Eps(y, b) => {
                bound.push(y.clone());
                let b = abs_f(b, bound, n);
                bound.pop();
                PTerm::Eps(y.clone(), Box::new(b))
            }
        }
    }
    fn abs_f(f: &PForm, bound: &mut Vec<String>, n: &mut usize) -> PForm {
        match f {
            PForm::True => PForm::True,
            PForm::False => PForm::False,
            PForm::Eq(a, b) => PForm::Eq(abs_t(a, bound, n), abs_t(b, bound, n)),
            PForm::Atom(p, args) => PForm::Atom(p.clone(), args.iter().map(|a| abs_t(a, bound, n)).collect()),
            PForm::Not(a) => PForm::Not(Box::new(abs_f(a, bound, n))),
            PForm::And(xs) => PForm::And(xs.iter().map(|x| abs_f(x, bound, n)).collect()),
            PForm::Or(xs) => PForm::Or(xs.iter().map(|x| abs_f(x, bound, n)).collect()),
            PForm::Imp(a, b) => PForm::Imp(Box::new(abs_f(a, bound, n)), Box::new(abs_f(b, bound, n))),
            PForm::Iff(a, b) => PForm::Iff(Box::new(abs_f(a, bound, n)), Box::new(abs_f(b, bound, n))),
            PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
                let k = bound.len();
                bound.extend(vs.iter().cloned());
                let b = Box::new(abs_f(b, bound, n));
                bound.truncate(k);
                if matches!(f, PForm::Forall(..)) {
                    PForm::Forall(vs.clone(), b)
                } else {
                    PForm::Exists(vs.clone(), b)
                }
            }
        }
    }
    // a parameter replaced by a term (the parameters are fresh names, which
    // no binder of the matrix captures)
    fn sub_t(t: &PTerm, x: &str, by: &PTerm) -> PTerm {
        match t {
            PTerm::Var(v) if v == x => by.clone(),
            PTerm::Var(v) => PTerm::Var(v.clone()),
            PTerm::App(f, args) => PTerm::App(f.clone(), args.iter().map(|a| sub_t(a, x, by)).collect()),
            PTerm::Eps(y, b) => PTerm::Eps(y.clone(), Box::new(sub_f(b, x, by))),
        }
    }
    fn sub_f(f: &PForm, x: &str, by: &PTerm) -> PForm {
        let s = |g: &PForm| sub_f(g, x, by);
        match f {
            PForm::True => PForm::True,
            PForm::False => PForm::False,
            PForm::Eq(a, b) => PForm::Eq(sub_t(a, x, by), sub_t(b, x, by)),
            PForm::Atom(p, args) => PForm::Atom(p.clone(), args.iter().map(|a| sub_t(a, x, by)).collect()),
            PForm::Not(a) => PForm::Not(Box::new(s(a))),
            PForm::And(xs) => PForm::And(xs.iter().map(s).collect()),
            PForm::Or(xs) => PForm::Or(xs.iter().map(s).collect()),
            PForm::Imp(a, b) => PForm::Imp(Box::new(s(a)), Box::new(s(b))),
            PForm::Iff(a, b) => PForm::Iff(Box::new(s(a)), Box::new(s(b))),
            PForm::Forall(vs, b) => PForm::Forall(vs.clone(), Box::new(s(b))),
            PForm::Exists(vs, b) => PForm::Exists(vs.clone(), Box::new(s(b))),
        }
    }
    // every epsilon term, nested ones included, with its number of parameters
    fn walk_t(t: &PTerm, out: &mut Vec<(PTerm, usize)>) {
        match t {
            PTerm::Var(_) => {}
            PTerm::App(_, args) => args.iter().for_each(|a| walk_t(a, out)),
            PTerm::Eps(y, b) => {
                let mut n = 0;
                let m = abs_f(b, &mut vec![y.clone()], &mut n);
                out.push((PTerm::Eps(y.clone(), Box::new(m)), n));
                walk_f(b, out);
            }
        }
    }
    fn walk_f(f: &PForm, out: &mut Vec<(PTerm, usize)>) {
        match f {
            PForm::True | PForm::False => {}
            PForm::Eq(a, b) => {
                walk_t(a, out);
                walk_t(b, out);
            }
            PForm::Atom(_, args) => args.iter().for_each(|a| walk_t(a, out)),
            PForm::Not(a) => walk_f(a, out),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| walk_f(x, out)),
            PForm::Imp(a, b) | PForm::Iff(a, b) => {
                walk_f(a, out);
                walk_f(b, out);
            }
            PForm::Forall(_, b) | PForm::Exists(_, b) => walk_f(b, out),
        }
    }
    let mut terms = Vec::new();
    for s in statements {
        walk_f(&s.form, &mut terms);
    }
    let v = |x: &str| PTerm::Var(x.to_string());
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for (m, n) in terms {
        if n == 0 || !seen.insert(show_formula(&PForm::Eq(m.clone(), m.clone()))) {
            continue;
        }
        let PTerm::Eps(y, body) = &m else { continue };
        for i in 1..=n {
            let a = format!("EpsEq_A{}", i);
            let at = |by: &str| PTerm::Eps(y.clone(), Box::new(sub_f(body, &a, &v(by))));
            let mut vs = vec!["EpsEq_X".to_string(), "EpsEq_Y".to_string()];
            vs.extend((1..=n).filter(|&j| j != i).map(|j| format!("EpsEq_A{}", j)));
            let body = PForm::Imp(
                Box::new(PForm::Eq(v("EpsEq_X"), v("EpsEq_Y"))),
                Box::new(PForm::Eq(at("EpsEq_X"), at("EpsEq_Y"))),
            );
            out.push(PForm::Forall(vs, Box::new(body)));
        }
    }
    out
}
