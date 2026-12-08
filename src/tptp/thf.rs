//! TPTP THF parser: the monomorphic part (TH0).

use super::parser::{Parser, Tok};
use std::sync::Arc;

#[derive(Debug, Clone)]
pub enum RawTy {
    Base(String),
    Fun(Box<RawTy>, Box<RawTy>),
}

/// A term or formula as written. The connectives are names (`&`, `=`, `~`),
/// applied like any other.
#[derive(Debug, Clone)]
pub enum Raw {
    Var(String),
    Name(String),
    App(Box<Raw>, Box<Raw>),
    /// `!`, `?`, `^` or `@+`, one variable and its type, and the body.
    Bind(&'static str, String, RawTy, Box<Raw>),
}

#[derive(Debug, Clone)]
pub enum ThfBody {
    /// The type of a symbol.
    Type(String, RawTy),
    Form(Raw),
}

#[derive(Debug, Clone)]
pub struct ThfStatement {
    pub name: String,
    pub role_name: String,
    pub body: ThfBody,
    /// As written.
    pub text: String,
    pub file: Arc<str>,
}

const BINDERS: [&str; 4] = ["!", "?", "^", "@+"];
const CONNECTIVES: [&str; 11] = ["&", "|", "=>", "<=>", "<~>", "<=", "~|", "~&", "=", "!=", "@="];
const CONSTANTS: [&str; 4] = ["!!", "??", "@@+", "@="];

fn app(f: Raw, x: Raw) -> Raw {
    Raw::App(Box::new(f), Box::new(x))
}

fn op(name: &str) -> Raw {
    Raw::Name(name.to_string())
}

impl Parser<'_> {
    /// The formula or type declaration of a statement.
    pub(super) fn thf_body(&mut self, role: &str) -> Result<ThfBody, String> {
        if role != "type" {
            return Ok(ThfBody::Form(self.thf_formula()?));
        }
        let mut open = 0;
        while self.is("(") {
            self.bump()?;
            open += 1;
        }
        let name = self.name()?;
        self.expect(":")?;
        let ty = self.thf_type()?;
        for _ in 0..open {
            self.expect(")")?;
        }
        Ok(ThfBody::Type(name, ty))
    }

    fn thf_type(&mut self) -> Result<RawTy, String> {
        let mut args = vec![self.thf_type_atom()?];
        while self.is("*") {
            self.bump()?;
            args.push(self.thf_type_atom()?);
        }
        if self.is(">") {
            self.bump()?;
            let mut t = self.thf_type()?;
            for a in args.into_iter().rev() {
                t = RawTy::Fun(Box::new(a), Box::new(t));
            }
            return Ok(t);
        }
        match <[RawTy; 1]>::try_from(args) {
            Ok([t]) => Ok(t),
            Err(_) => self.lex.err("product types are not supported"),
        }
    }

    fn thf_type_atom(&mut self) -> Result<RawTy, String> {
        if self.is("(") {
            self.bump()?;
            let t = self.thf_type()?;
            self.expect(")")?;
            return Ok(t);
        }
        match self.bump()? {
            Tok::Lower(s) if !self.is("(") && !self.is("@") => Ok(RawTy::Base(s)),
            _ => self.lex.err("polymorphic types are not supported"),
        }
    }

    fn thf_formula(&mut self) -> Result<Raw, String> {
        let first = self.thf_junction("|")?;
        for c in ["<=>", "<~>", "=>", "<=", "~|", "~&"] {
            if self.is(c) {
                self.bump()?;
                let b = self.thf_formula()?;
                return Ok(app(app(op(c), first), b));
            }
        }
        Ok(first)
    }

    fn thf_junction(&mut self, c: &str) -> Result<Raw, String> {
        let next = |p: &mut Self| if c == "|" { p.thf_junction("&") } else { p.thf_unit() };
        let mut xs = vec![next(self)?];
        while self.is(c) {
            self.bump()?;
            xs.push(next(self)?);
        }
        let mut t = xs.pop().unwrap();
        while let Some(x) = xs.pop() {
            t = app(app(op(c), x), t);
        }
        Ok(t)
    }

    /// Does the current token start a formula with `~` or a binder, rather
    /// than name one?
    fn thf_prefix(&mut self) -> Result<bool, String> {
        let next = match &self.tok {
            Tok::Sym(s) if *s == "~" || BINDERS.contains(s) => self.peek()?,
            _ => return Ok(false),
        };
        Ok(!matches!(next, Tok::Sym("@") | Tok::Sym(")")))
    }

    fn thf_unit(&mut self) -> Result<Raw, String> {
        let t = self.thf_apply()?;
        self.thf_equation(t)
    }

    /// What `~` or a binder applies to: an application needs parentheses.
    fn thf_body_unit(&mut self) -> Result<Raw, String> {
        if self.thf_prefix()? {
            return self.thf_prefixed();
        }
        let t = self.thf_primary()?;
        self.thf_equation(t)
    }

    fn thf_prefixed(&mut self) -> Result<Raw, String> {
        if self.is("~") {
            self.bump()?;
            return Ok(app(op("~"), self.thf_body_unit()?));
        }
        self.thf_binder()
    }

    /// `t`, or the equation that it starts.
    fn thf_equation(&mut self, t: Raw) -> Result<Raw, String> {
        for c in ["=", "!="] {
            if self.is(c) {
                self.bump()?;
                let r = self.thf_apply()?;
                return Ok(app(app(op(c), t), r));
            }
        }
        Ok(t)
    }

    fn thf_binder(&mut self) -> Result<Raw, String> {
        let Tok::Sym(b) = self.bump()? else { unreachable!("a binder") };
        self.expect("[")?;
        let mut vars = Vec::new();
        loop {
            let v = match self.bump()? {
                Tok::Upper(v) => v,
                t => return self.lex.err(&format!("expected a variable, found {:?}", t)),
            };
            let ty = if self.is(":") {
                self.bump()?;
                self.thf_type()?
            } else {
                RawTy::Base("$i".into())
            };
            vars.push((v, ty));
            if !self.is(",") {
                break;
            }
            self.bump()?;
        }
        self.expect("]")?;
        self.expect(":")?;
        let mut t = self.thf_body_unit()?;
        for (v, ty) in vars.into_iter().rev() {
            t = Raw::Bind(b, v, ty, Box::new(t));
        }
        Ok(t)
    }

    fn thf_apply(&mut self) -> Result<Raw, String> {
        let mut t = if self.thf_prefix()? { self.thf_prefixed()? } else { self.thf_primary()? };
        while self.is("@") {
            self.bump()?;
            let x = if self.thf_prefix()? { self.thf_prefixed()? } else { self.thf_primary()? };
            t = app(t, x);
        }
        Ok(t)
    }

    fn thf_primary(&mut self) -> Result<Raw, String> {
        match self.bump()? {
            Tok::Upper(v) => Ok(Raw::Var(v)),
            Tok::Lower(f) => {
                let mut t = Raw::Name(f);
                if self.is("(") {
                    loop {
                        self.bump()?;
                        t = app(t, self.thf_formula()?);
                        if !self.is(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                }
                Ok(t)
            }
            Tok::Sym(s) if s == "~" || CONSTANTS.contains(&s) => Ok(op(s)),
            Tok::Sym("(") => {
                let t = match self.tok {
                    Tok::Sym(s) if CONNECTIVES.contains(&s) => {
                        self.bump()?;
                        op(s)
                    }
                    _ => self.thf_formula()?,
                };
                self.expect(")")?;
                Ok(t)
            }
            t => self.lex.err(&format!("expected a term, found {:?} (or syntax that is not supported)", t)),
        }
    }
}
