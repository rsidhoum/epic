//! TPTP FOF/CNF parser, extended with epsilon terms.
//!
//! An epsilon term is written with TPTP's choice binder in term position:
//! `@+[X] : p(X)` (optionally parenthesised) denotes `eps X. p(X)`. Epsilon
//! terms may be nested and mixed with quantifiers.

use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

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
        let mut p = Parser::new(&src, &path.display().to_string())?;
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
            if p.is(",") {
                p.skip_annotations()?;
            }
            p.expect(")")?;
            p.expect(".")?;
            if let Some(sel) = select {
                if !sel.contains(&name) {
                    continue;
                }
            }
            let role = match role.as_str() {
                "conjecture" => Role::Conjecture,
                "negated_conjecture" => Role::NegatedConjecture,
                "axiom" | "hypothesis" | "definition" | "assumption" | "lemma" | "theorem" | "corollary"
                | "plain" => Role::Axiom,
                r => return p.lex.err(&format!("unsupported role '{}'", r)),
            };
            self.statements.push(Statement { name, role, form });
        }
    }
}
