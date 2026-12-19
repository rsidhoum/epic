//! TPTP problems (FOF, CNF and THF), extended with epsilon terms: syntax,
//! parser, printer, and the equality axioms.

mod equality;
mod parser;
mod printer;
mod thf;

pub use equality::{EQUALITY_AXIOMS, THEORY_EQUALITY, definition_weights, equality_axioms, uses_equality};
pub use parser::Loader;
#[cfg(test)]
pub use parser::formula;
pub use printer::{leaf, show_formula, show_statement};
pub use thf::{Raw, RawTy, ThfBody, ThfStatement};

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

impl Role {
    pub fn parse(name: &str) -> Option<Role> {
        Some(match name {
            "conjecture" => Role::Conjecture,
            "negated_conjecture" => Role::NegatedConjecture,
            "axiom" | "hypothesis" | "definition" | "assumption" | "lemma" | "theorem" | "corollary"
            | "plain" => Role::Axiom,
            _ => return None,
        })
    }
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
    /// The higher-order formula that `form` translates, as written.
    pub thf: Option<Arc<str>>,
    /// With `--shuffle`, the statement as the input has it: `form` is a
    /// reordering of its formula.
    pub written: Option<Arc<Written>>,
}

/// A statement as the input has it, before `--shuffle` moved it and
/// reordered the operands in its formula.
#[derive(Debug)]
pub struct Written {
    /// Its place among the statements.
    pub index: usize,
    /// Its formula, which a proof cites.
    pub form: PForm,
}

impl Statement {
    /// The formula as the input writes it.
    pub fn written_form(&self) -> &PForm {
        self.written.as_ref().map_or(&self.form, |w| &w.form)
    }
}

fn free_vars_term(t: &PTerm, bound: &mut Vec<String>, out: &mut Vec<String>) {
    match t {
        PTerm::Var(v) => {
            if !bound.contains(v) && !out.contains(v) {
                out.push(v.clone());
            }
        }
        PTerm::App(_, args) => args.iter().for_each(|a| free_vars_term(a, bound, out)),
        PTerm::Eps(x, body) => {
            bound.push(x.clone());
            free_vars(body, bound, out);
            bound.pop();
        }
    }
}

/// The free variables of `f`, in order of occurrence, added to `out`.
pub fn free_vars(f: &PForm, bound: &mut Vec<String>, out: &mut Vec<String>) {
    match f {
        PForm::True | PForm::False => {}
        PForm::Atom(_, args) => args.iter().for_each(|a| free_vars_term(a, bound, out)),
        PForm::Eq(a, b) => {
            free_vars_term(a, bound, out);
            free_vars_term(b, bound, out);
        }
        PForm::Not(a) => free_vars(a, bound, out),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| free_vars(x, bound, out)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            free_vars(a, bound, out);
            free_vars(b, bound, out);
        }
        PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
            let n = bound.len();
            bound.extend(vs.iter().cloned());
            free_vars(b, bound, out);
            bound.truncate(n);
        }
    }
}

fn has_eps_term(t: &PTerm) -> bool {
    match t {
        PTerm::Var(_) => false,
        PTerm::App(_, args) => args.iter().any(has_eps_term),
        PTerm::Eps(..) => true,
    }
}

/// Does `f` have epsilon terms?
pub fn has_eps(f: &PForm) -> bool {
    match f {
        PForm::True | PForm::False => false,
        PForm::Atom(_, args) => args.iter().any(has_eps_term),
        PForm::Eq(a, b) => has_eps_term(a) || has_eps_term(b),
        PForm::Not(a) => has_eps(a),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().any(has_eps),
        PForm::Imp(a, b) | PForm::Iff(a, b) => has_eps(a) || has_eps(b),
        PForm::Forall(_, b) | PForm::Exists(_, b) => has_eps(b),
    }
}
