//! A problem, loaded and translated.

use crate::hol::{self, Sorts, TEMPLATES};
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
    /// The types of the symbols of a higher-order problem.
    pub sorts: Option<Sorts>,
}

/// What a strategy uses of a problem.
pub struct Using {
    /// Equality is native: its axioms are left out.
    pub native: bool,
    /// Per input formula, is it left out?
    pub left_out: Vec<bool>,
}

/// Why a problem cannot be read: the SZS status and a message.
pub struct Rejected {
    pub status: &'static str,
    pub message: String,
}

fn rejected(message: String) -> Rejected {
    let unsupported = message.contains("not supported") || message.contains("unsupported");
    Rejected { status: if unsupported { "Inappropriate" } else { "SyntaxError" }, message }
}

/// The formulas of a problem file and those it includes; a higher-order
/// problem is translated, and has the types of its symbols.
pub fn load(file: &Path, root: Option<PathBuf>) -> Result<(Vec<Statement>, Option<Sorts>), Rejected> {
    let mut loader = Loader::new(root);
    loader.load(file, None).map_err(rejected)?;
    if loader.thf.is_empty() {
        return Ok((loader.statements, None));
    }
    if !loader.statements.is_empty() {
        return Err(rejected("thf mixed with fof or cnf is not supported".into()));
    }
    let ext = std::env::var("EPIC_EXT").map_or(true, |v| v != "0");
    let (statements, sorts) = hol::encode(&loader.thf, ext).map_err(rejected)?;
    Ok((statements, Some(sorts)))
}

impl Problem {
    /// The problem, translated in `st`, with the equality axioms if it
    /// uses equality.
    pub fn new(
        name: String,
        mut statements: Vec<Statement>,
        sorts: Option<Sorts>,
        st: &mut Store,
    ) -> Result<Self, Rejected> {
        if tptp::uses_equality(&statements) {
            statements.extend(tptp::equality_axioms(&statements));
        }
        let inputs = translate::translate(st, &statements, sorts.as_ref())
            .map_err(|message| Rejected { status: "Inappropriate", message })?;
        Ok(Problem { name, statements, inputs, sorts })
    }

    pub fn has_conjecture(&self) -> bool {
        self.statements.iter().any(|s| s.role == Role::Conjecture)
    }

    /// What a strategy uses of the problem: equality natively (unless
    /// `axioms`), and the lambda templates if `lambdas`.
    pub fn using(&self, st: &Store, axioms: bool, lambdas: bool) -> Using {
        let eq = |s: &Statement| &*s.file == tptp::EQUALITY_AXIOMS;
        // equality stays a predicate if the problem has none, or if it has
        // epsilon terms, which equality does not see through
        let native = !axioms && !st.per_occurrence && self.statements.iter().any(eq);
        let left_out = |s: &Statement| {
            // (the inequality of distinct objects is no theorem)
            native && eq(s) && !s.name.starts_with("epic_equality_distinct")
                || !lambdas && &*s.file == TEMPLATES
        };
        let all = |i: &Input| i.sources.iter().all(|&k| left_out(&self.statements[k]));
        Using { native, left_out: self.inputs.iter().map(all).collect() }
    }

    /// Are there lambda templates?
    pub fn has_templates(&self) -> bool {
        self.statements.iter().any(|s| &*s.file == TEMPLATES)
    }

    /// The formulas with their epsilon terms of universal force read as
    /// variables; `None` if they do not match the input formulas.
    pub fn lift(&self, st: &mut Store) -> Option<Vec<Lifted>> {
        let lifted = translate::lift(st, &self.statements, self.sorts.as_ref()).ok()?;
        let matches = lifted.len() == self.inputs.len()
            && lifted.iter().zip(&self.inputs).all(|(l, i)| l.orig == i.form);
        matches.then_some(lifted)
    }
}
