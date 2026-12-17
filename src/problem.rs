//! A problem, loaded and translated.

use crate::hol::{self, DEFINITIONS, EXTENSIONALITY, Head, Sorts, TEMPLATES};
use crate::raw;
use crate::sine::{Guess, Selection, Symbols, UNREACHED};
use crate::store::Store;
use crate::tptp::{self, Loader, Role, Statement};
use crate::translate::{self, Input, Lifted};
use crate::unused;
use std::path::{Path, PathBuf};

pub struct Problem {
    pub name: String,
    /// The formulas of the problem, then the equality axioms if it uses
    /// equality.
    pub statements: Vec<Statement>,
    /// Their translation; with epsilon terms in the statements, also the
    /// schemas of these terms (`crate::raw`), before the conjecture.
    pub inputs: Vec<Input>,
    /// Those schemas, as clauses read them.
    schemas: Vec<Lifted>,
    /// The types of the symbols of a higher-order problem.
    pub sorts: Option<Sorts>,
    /// The symbols of the statements, for the axiom selection.
    symbols: Symbols,
    /// The formulas of `--hints`: never inputs, only what the search may
    /// aim at.
    pub hints: Vec<Statement>,
}

/// What a strategy uses of a problem.
pub struct Using<'a> {
    /// Equality is native: its axioms are left out.
    pub native: bool,
    /// Per input formula, is it left out (native equality, settings,
    /// axiom selection)?
    pub left_out: Vec<bool>,
    /// Per input formula, is it the goal: the negated conjecture, or a
    /// negated conjecture clause, or with `gtg` a formula guessed as goal?
    pub goal: Vec<bool>,
    /// In a higher-order problem, the types of its symbols; per input
    /// formula, what it defines.
    pub higher: Option<(&'a Sorts, Vec<Option<Head>>)>,
    /// Per input formula, the round of the axiom selection that reaches
    /// it: 0 for the goal, `UNREACHED` if none does (see `sine`). With the
    /// strategy's selection settings, or the default ones, even if nothing
    /// is left out.
    pub level: Vec<u32>,
    /// The formulas of `--hints`.
    pub hints: &'a [Statement],
    /// Per input formula, is it one of εpic's own axioms (equality, the
    /// encoding of a higher-order problem)? A search never leaves their
    /// clauses out.
    pub own: Vec<bool>,
}

impl Using<'_> {
    /// The number of input formulas used.
    pub fn kept(&self) -> usize {
        self.left_out.iter().filter(|&&x| !x).count()
    }

    /// The number of rounds of the selection that reach an input, the
    /// goal's included.
    pub fn levels(&self) -> u32 {
        self.level.iter().filter(|&&l| l != UNREACHED).max().map_or(0, |&l| l + 1)
    }

    /// Per input formula, its level, where an input that the selection
    /// does not reach is one round further than the last, as Vampire's
    /// `sine_to_age` puts it.
    pub fn input_levels(&self) -> Vec<u32> {
        let last = self.levels();
        self.level.iter().map(|&l| if l == UNREACHED { last } else { l }).collect()
    }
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
/// problem is translated, and has the types of its symbols. With
/// `questions`, a first-order statement of role `question` is read as a
/// conjecture.
pub fn load(
    file: &Path,
    root: Option<PathBuf>,
    questions: bool,
) -> Result<(Vec<Statement>, Option<Sorts>), Rejected> {
    let mut loader = Loader::new(root);
    loader.questions = questions;
    loader.load(file, None).map_err(rejected)?;
    if loader.thf.is_empty() {
        return Ok((loader.statements, None));
    }
    if !loader.statements.is_empty() {
        return Err(rejected("thf mixed with fof or cnf is not supported".into()));
    }
    let (statements, sorts) = hol::encode(&loader.thf).map_err(rejected)?;
    Ok((statements, Some(sorts)))
}

/// The formulas of a file of hints (`--hints`), FOF or CNF: each is read
/// as an axiom whatever its role, since a hint is a formula that the
/// search may derive, not one to refute.
pub fn load_hints(file: &Path, root: Option<PathBuf>) -> Result<Vec<Statement>, String> {
    let (hints, sorts) = load(file, root, false).map_err(|e| e.message)?;
    if sorts.is_some() {
        return Err("hints in thf are not supported".into());
    }
    Ok(hints.into_iter().map(|s| Statement { role: Role::Axiom, ..s }).collect())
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
        let inappropriate = |message| Rejected { status: "Inappropriate", message };
        let mut inputs = translate::translate(st, &statements, sorts.as_ref()).map_err(inappropriate)?;
        let mut schemas = Vec::new();
        if sorts.is_none() && st.per_occurrence {
            let mut more = Vec::new();
            for schema in raw::schemas(st, &statements).map_err(inappropriate)? {
                // nothing new is trusted: the searches get the very
                // formula that the constructor of critical formulas makes
                let form = st.critical(schema.pair.0, schema.pair.1);
                assert_eq!(form, schema.lifted.orig, "the schema of an epsilon term is not critical");
                let critical = Some(schema.pair);
                more.push(Input {
                    role: Role::Axiom,
                    form,
                    sources: Vec::new(),
                    choice: Vec::new(),
                    critical,
                });
                schemas.push(schema.lifted);
            }
            // the conjecture stays the last input, as `translate::lift`
            // has it
            let conjecture = inputs.last().is_some_and(|i| i.role == Role::Conjecture);
            let at = inputs.len() - conjecture as usize;
            inputs.splice(at..at, more);
        }
        let symbols = Symbols::new(&statements);
        Ok(Problem { name, statements, inputs, schemas, sorts, symbols, hints: Vec::new() })
    }

    /// The number of input formulas that are assumptions: all of them, but
    /// the schemas of the epsilon terms of the input (`crate::raw`).
    pub fn assumptions(&self) -> usize {
        self.inputs.iter().filter(|i| i.critical.is_none()).count()
    }

    pub fn has_conjecture(&self) -> bool {
        self.statements.iter().any(|s| s.role == Role::Conjecture)
    }

    /// Per input formula, is it a goal: the conjecture, or if the problem
    /// has none, a formula that `guess` takes for one (see `sine`).
    pub fn goals(&self, guess: Option<Guess>) -> Vec<bool> {
        let goal = self.symbols.goals(guess);
        let is_goal = |i: &Input| i.sources.iter().any(|&k| goal.get(k) == Some(&true));
        self.inputs.iter().map(is_goal).collect()
    }

    /// What a strategy uses of the problem: equality natively (unless
    /// `axioms`); of a higher-order problem the lambda templates if
    /// `lambdas`, and no extensionality if `noext`; only the axioms that
    /// the selection takes, if any, from the goal it may guess; not the
    /// unused definitions, if `select.unused`.
    pub fn using(
        &self,
        st: &Store,
        axioms: bool,
        lambdas: bool,
        noext: bool,
        select: Selection,
    ) -> Using<'_> {
        let sine = select.sine;
        let eq = |s: &Statement| &*s.file == tptp::EQUALITY_AXIOMS;
        // equality stays a predicate if the problem has none, or if it has
        // epsilon terms, which equality does not see through
        let native = !axioms && !st.per_occurrence && self.statements.iter().any(eq);
        let levels = self.symbols.levels(&sine.unwrap_or_default(), select.guess);
        let unused = if select.unused { unused::definitions(&self.statements) } else { Vec::new() };
        let left_out = |k: usize| {
            let s = &self.statements[k];
            // (the inequality of distinct objects is no theorem)
            native && eq(s) && !s.name.starts_with("epic_equality_distinct")
                || !lambdas && &*s.file == TEMPLATES
                || noext && &*s.file == EXTENSIONALITY
                || sine.is_some() && levels.get(k) == Some(&UNREACHED)
                || unused.get(k) == Some(&true)
        };
        // (the schema of an epsilon term comes from no statement, and stays)
        let all = |i: &Input| i.critical.is_none() && i.sources.iter().all(|&k| left_out(k));
        let reached =
            |i: &Input| i.sources.iter().map(|&k| levels.get(k).copied().unwrap_or(0)).min().unwrap_or(0);
        let higher = self.sorts.as_ref().map(|sorts| {
            let definition = |i: &Input| {
                let s = &self.statements[i.sources[0]];
                [DEFINITIONS, TEMPLATES].contains(&&*s.file).then(|| sorts.defines(&s.form)).flatten()
            };
            (sorts, self.inputs.iter().map(definition).collect())
        });
        let goal = self.goals(select.guess);
        let (left_out, level) =
            (self.inputs.iter().map(all).collect(), self.inputs.iter().map(reached).collect());
        let own_file = |k: usize| {
            [tptp::EQUALITY_AXIOMS, DEFINITIONS, EXTENSIONALITY, TEMPLATES]
                .contains(&&*self.statements[k].file)
        };
        let own = self.inputs.iter().map(|i| i.sources.iter().any(|&k| own_file(k))).collect();
        Using { native, left_out, goal, higher, level, hints: &self.hints, own }
    }

    /// The problem with the definitions of some lambda terms, if any.
    pub fn with(&self, defined: &[(Statement, Input)]) -> Option<Problem> {
        if defined.is_empty() {
            return None;
        }
        let (mut statements, mut inputs) = (self.statements.clone(), self.inputs.clone());
        statements.extend(defined.iter().map(|d| d.0.clone()));
        inputs.extend(defined.iter().map(|d| d.1.clone()));
        let symbols = self.symbols.clone();
        let (schemas, hints) = (self.schemas.clone(), self.hints.clone());
        Some(Problem { name: self.name.clone(), statements, inputs, schemas, sorts: None, symbols, hints })
    }

    /// The formulas with their epsilon terms of universal force read as
    /// variables; `None` if they do not match the input formulas.
    pub fn lift(&self, st: &mut Store) -> Option<Vec<Lifted>> {
        let mut lifted = translate::lift(st, &self.statements, self.sorts.as_ref()).ok()?;
        // the schemas come before the conjecture, as among the inputs
        let at = lifted.len() - self.has_conjecture() as usize;
        lifted.splice(at..at, self.schemas.iter().cloned());
        let matches = lifted.len() == self.inputs.len()
            && lifted.iter().zip(&self.inputs).all(|(l, i)| l.orig == i.form);
        matches.then_some(lifted)
    }

    /// For the tests: the problem whose axioms are the clauses `forms`.
    #[cfg(test)]
    pub fn of_clauses(st: &mut Store, forms: Vec<tptp::PForm>) -> Problem {
        let statement = |(k, form)| Statement {
            name: format!("c{k}"),
            role: Role::Axiom,
            form,
            role_name: "axiom".into(),
            cnf: true,
            file: "test".into(),
            thf: None,
            written: None,
        };
        let statements = forms.into_iter().enumerate().map(statement).collect();
        Problem::new("test".into(), statements, None, st).ok().unwrap()
    }
}
