//! A problem, loaded and translated.

use crate::store::Store;
use crate::tptp::{self, Loader, Role, Statement};
use crate::translate::{self, Input, Lifted};
use std::path::{Path, PathBuf};

pub struct Problem {
    pub name: String,
    /// The formulas of the problem, then the equality axioms if it uses
    /// equality.
    pub statements: Vec<Statement>,
    /// Their translation.
    pub inputs: Vec<Input>,
}

/// Why a problem cannot be read: the SZS status and a message.
pub struct Rejected {
    pub status: &'static str,
    pub message: String,
}

/// The formulas of a problem file and those it includes.
pub fn load(file: &Path, root: Option<PathBuf>) -> Result<Vec<Statement>, Rejected> {
    let mut loader = Loader::new(root);
    loader.load(file, None).map_err(|message| {
        let unsupported = message.contains("not supported") || message.contains("unsupported");
        Rejected { status: if unsupported { "Inappropriate" } else { "SyntaxError" }, message }
    })?;
    Ok(loader.statements)
}

impl Problem {
    /// The problem, translated in `st`. Equality is an ordinary predicate
    /// with its axioms.
    pub fn new(name: String, mut statements: Vec<Statement>, st: &mut Store) -> Result<Self, Rejected> {
        if tptp::uses_equality(&statements) {
            statements.extend(tptp::equality_axioms(&statements));
        }
        let inputs = translate::translate(st, &statements)
            .map_err(|message| Rejected { status: "Inappropriate", message })?;
        Ok(Problem { name, statements, inputs })
    }

    pub fn has_conjecture(&self) -> bool {
        self.statements.iter().any(|s| s.role == Role::Conjecture)
    }

    /// The formulas with their epsilon terms of universal force read as
    /// variables; `None` if they do not match the input formulas.
    pub fn lift(&self, st: &mut Store) -> Option<Vec<Lifted>> {
        let lifted = translate::lift(st, &self.statements).ok()?;
        let matches = lifted.len() == self.inputs.len()
            && lifted.iter().zip(&self.inputs).all(|(l, i)| l.orig == i.form);
        matches.then_some(lifted)
    }
}
