//! Finite models, checked by evaluation.
//!
//! A `Structure` has the domain `0..n` and a table for each function and
//! predicate symbol; `=` is identity. Each epsilon symbol `epsK` is read as
//! the least-witness choice function: `epsK(v1..vm)` is the least `d` at
//! which the body of type K is true with `X0 := d, X1 := v1, ..`, and 0 if
//! there is none. Then every critical formula `A(t) => A(eps x. A)` is
//! true: if `A(t)` holds, a witness exists, and the least one is a
//! witness. So a structure in which every input formula is true satisfies
//! the input and every critical formula: no refutation exists.
//!
//! Under any choice function, `A(eps x. A)` holds exactly when
//! `? [x] : A` does, and `A(eps x. ~A)` exactly when `! [x] : A` does. So
//! an input formula is true exactly when the statement it translates is,
//! and the negated conjecture input exactly when the conjectures are not
//! all true: the structure is a model of the axioms in which the
//! conjecture is false (CounterSatisfiable), or of the problem
//! (Satisfiable).
//!
//! The claim rests on two evaluations written apart, which must agree: of
//! the input formulas, epsilon terms read as above (`Eval`), and of the
//! statements as they are written, quantifiers enumerated over the domain
//! and the free variables of clauses universal (`Direct`). Both use every
//! input and every statement, whatever a strategy leaves out. It does not
//! apply to higher-order problems, to inputs with epsilon terms of their
//! own, nor to interpreted symbols (`applies`).

use crate::problem::Problem;
use crate::store::{FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use crate::tptp::{PForm, PTerm, Role, free_vars};
use rustc_hash::FxHashMap;

/// The most evaluation steps of a check: beyond, no claim.
const MAX_STEPS: u64 = 100_000_000;

/// A finite structure.
#[derive(Clone, Debug, Default)]
pub struct Structure {
    /// The size of the domain `0..n`.
    pub n: u32,
    /// The table of a function symbol, by its arguments in mixed radix
    /// (`sum args[i] * n^i`); a missing one is 0 everywhere.
    pub funcs: FxHashMap<SymId, Vec<u32>>,
    /// The same for predicate symbols; a missing one is false everywhere.
    pub preds: FxHashMap<SymId, Vec<bool>>,
    /// The closed term that each element is, when the search knows it
    /// (`herbrand`); else empty. Only printed, never checked.
    pub terms: Vec<TermId>,
}

impl Structure {
    /// The place of the arguments in a table.
    pub fn index(&self, args: &[u32]) -> usize {
        let n = self.n as usize;
        args.iter().rev().fold(0usize, |i, &a| i.saturating_mul(n).saturating_add(a as usize))
    }

    /// The size of the table of a symbol of this arity, if not too large.
    pub fn table_size(&self, arity: u32) -> Option<usize> {
        (self.n as usize).checked_pow(arity)
    }

    fn func(&self, f: SymId, args: &[u32]) -> u32 {
        self.funcs.get(&f).and_then(|t| t.get(self.index(args)).copied()).unwrap_or(0)
    }

    fn pred(&self, p: SymId, args: &[u32]) -> bool {
        self.preds.get(&p).and_then(|t| t.get(self.index(args)).copied()).unwrap_or(false)
    }
}

/// A structure that both evaluations found to be a model of the problem.
/// Only `check` makes one: a status that needs it rests on that check.
pub struct Checked {
    structure: Structure,
    /// The number of input formulas evaluated.
    inputs: usize,
    /// The number of statements evaluated, the conjectures left out.
    axioms: usize,
}

impl Checked {
    pub fn structure(&self) -> &Structure {
        &self.structure
    }

    /// The line that says what was checked.
    pub fn claim(&self, conjecture: bool) -> String {
        let (n, inputs, axioms) = (self.structure.n, self.inputs, self.axioms);
        if conjecture {
            format!(
                "% A model of size {n} makes the {inputs} input formulas and the {axioms} axioms true and the \
                 conjecture false, checked by evaluation."
            )
        } else {
            format!(
                "% A model of size {n} makes the {inputs} input formulas and the {axioms} statements true, \
                 checked by evaluation."
            )
        }
    }
}

/// Can a finite structure be checked on this problem? Not on a
/// higher-order one, nor when the input has epsilon terms of its own, nor
/// when it has interpreted symbols: a function or predicate name must
/// start with a lowercase letter or `'`, which leaves out `$` words,
/// distinct objects (`"a"`) and numbers (`1`, `-1`, `+2.5`).
pub fn applies(problem: &Problem, st: &Store) -> Result<(), &'static str> {
    fn plain(name: &str) -> bool {
        name.starts_with(|c: char| c.is_ascii_lowercase() || c == '\'')
    }
    fn term(t: &PTerm) -> bool {
        match t {
            PTerm::Var(_) => true,
            PTerm::App(f, args) => plain(f) && args.iter().all(term),
            PTerm::Eps(..) => false,
        }
    }
    fn form(f: &PForm) -> bool {
        match f {
            PForm::True | PForm::False => true,
            PForm::Atom(p, args) => plain(p) && args.iter().all(term),
            PForm::Eq(a, b) => term(a) && term(b),
            PForm::Not(a) => form(a),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().all(form),
            PForm::Imp(a, b) | PForm::Iff(a, b) => form(a) && form(b),
            PForm::Forall(_, b) | PForm::Exists(_, b) => form(b),
        }
    }
    if problem.sorts.is_some() {
        return Err("a higher-order problem");
    }
    if st.per_occurrence {
        return Err("epsilon terms in the input");
    }
    if !problem.statements.iter().all(|s| form(&s.form)) {
        return Err("interpreted symbols");
    }
    Ok(())
}

/// Checks that `m` is a model of the problem by both evaluations. The
/// error says why not; a disagreement of the two is a bug.
pub fn check(st: &Store, problem: &Problem, m: Structure) -> Result<Checked, String> {
    applies(problem, st)?;
    well_formed(st, &m)?;
    let mut steps = 0;
    let long = || format!("the check of the model of size {} takes over {MAX_STEPS} steps", m.n);
    let inputs = input_values(st, problem, &m, MAX_STEPS, &mut steps).ok_or_else(long)?;
    let statements = statement_values(st, problem, &m, MAX_STEPS, &mut steps).ok_or_else(long)?;
    let failed_input = inputs.iter().position(|&v| !v);
    let failed_statement = holds(problem, &statements).err();
    match (failed_input, failed_statement) {
        (None, None) => {
            let axioms = problem.statements.iter().filter(|s| s.role != Role::Conjecture).count();
            Ok(Checked { structure: m, inputs: inputs.len(), axioms })
        }
        (Some(i), Some(_)) => {
            let name = problem.inputs[i].sources.iter().map(|&k| problem.statements[k].name.as_str());
            Err(format!(
                "the model of size {} fails the input of {}",
                m.n,
                name.collect::<Vec<_>>().join(", ")
            ))
        }
        _ => Err("the two evaluations of the model disagree (a bug)".into()),
    }
}

/// Do the values of the statements make a model? The axioms and negated
/// conjectures must be true, and the conjectures not all true; else the
/// name of one that fails.
fn holds(problem: &Problem, values: &[bool]) -> Result<(), String> {
    let mut conjectures = Vec::new();
    for (s, &v) in problem.statements.iter().zip(values) {
        match s.role {
            Role::Conjecture => conjectures.push(v),
            Role::Axiom | Role::NegatedConjecture if !v => return Err(s.name.clone()),
            _ => {}
        }
    }
    if !conjectures.is_empty() && conjectures.iter().all(|&v| v) {
        return Err("the conjecture".into());
    }
    Ok(())
}

/// Are the tables of the size the symbols need, and their values in the
/// domain?
fn well_formed(st: &Store, m: &Structure) -> Result<(), String> {
    if m.n == 0 {
        return Err("an empty domain".into());
    }
    let size = |f: SymId| m.table_size(st.syms.get(f as usize).map_or(u32::MAX, |s| s.arity));
    for (&f, t) in &m.funcs {
        let kind = st.syms.get(f as usize).map(|s| s.kind);
        if kind != Some(SymKind::Func) || size(f) != Some(t.len()) || t.iter().any(|&v| v >= m.n) {
            return Err(format!("a bad table of function {f}"));
        }
    }
    for (&p, t) in &m.preds {
        let kind = st.syms.get(p as usize).map(|s| s.kind);
        if kind != Some(SymKind::Pred) || size(p) != Some(t.len()) {
            return Err(format!("a bad table of predicate {p}"));
        }
    }
    Ok(())
}

/// The value of each input formula, epsilon terms read as least-witness
/// choice functions; `None` past `limit` steps.
fn input_values(
    st: &Store,
    problem: &Problem,
    m: &Structure,
    limit: u64,
    steps: &mut u64,
) -> Option<Vec<bool>> {
    let eq = st.find_sym("=", 2, true);
    let mut e = Eval { st, m, eq, memo: FxHashMap::default(), steps: *steps, limit };
    let values = problem.inputs.iter().map(|i| e.form(i.form, &[])).collect();
    *steps = e.steps;
    values
}

/// The value of each statement as it is written, its free variables
/// universal; `None` past `limit` steps.
fn statement_values(
    st: &Store,
    problem: &Problem,
    m: &Structure,
    limit: u64,
    steps: &mut u64,
) -> Option<Vec<bool>> {
    let mut d = Direct { st, m, steps: *steps, limit };
    let mut values = Vec::new();
    for s in &problem.statements {
        let mut vars = Vec::new();
        free_vars(&s.form, &mut Vec::new(), &mut vars);
        let v = d.quantified(&vars, &s.form, false, &mut Vec::new());
        values.push(v?);
    }
    *steps = d.steps;
    Some(values)
}

/// The evaluation of the formulas of the store.
struct Eval<'s> {
    st: &'s Store,
    m: &'s Structure,
    eq: Option<SymId>,
    /// The values of the epsilon terms: by type and arguments.
    memo: FxHashMap<(u32, Box<[u32]>), u32>,
    steps: u64,
    limit: u64,
}

impl Eval<'_> {
    fn tick(&mut self) -> Option<()> {
        self.steps += 1;
        (self.steps <= self.limit).then_some(())
    }

    /// The value of a term; `env[v]` is that of the variable `Xv`.
    fn term(&mut self, t: TermId, env: &[u32]) -> Option<u32> {
        self.tick()?;
        let st = self.st;
        match &st.terms[t as usize].node {
            TermNode::Var(v) => env.get(*v as usize).copied(),
            TermNode::App(f, args) => {
                let mut vals = Vec::with_capacity(args.len());
                for &a in args.iter() {
                    vals.push(self.term(a, env)?);
                }
                match st.syms[*f as usize].kind {
                    SymKind::Eps(k) => self.choose(k, vals),
                    _ => Some(self.m.func(*f, &vals)),
                }
            }
        }
    }

    /// The least witness of type `k` at the parameters `params`, or 0.
    fn choose(&mut self, k: u32, params: Vec<u32>) -> Option<u32> {
        let key = (k, params.into_boxed_slice());
        if let Some(&d) = self.memo.get(&key) {
            return Some(d);
        }
        let body = self.st.types[k as usize].body;
        let mut env = Vec::with_capacity(key.1.len() + 1);
        env.push(0);
        env.extend_from_slice(&key.1);
        let mut least = 0;
        for d in 0..self.m.n {
            env[0] = d;
            if self.form(body, &env)? {
                least = d;
                break;
            }
        }
        self.memo.insert(key, least);
        Some(least)
    }

    fn form(&mut self, f: FId, env: &[u32]) -> Option<bool> {
        self.tick()?;
        let st = self.st;
        Some(match &st.forms[f as usize] {
            FNode::True => true,
            FNode::False => false,
            FNode::Atom(a) => {
                let info = &st.atoms[*a as usize];
                let mut vals = Vec::with_capacity(info.args.len());
                for &t in info.args.iter() {
                    vals.push(self.term(t, env)?);
                }
                if Some(info.pred) == self.eq { vals[0] == vals[1] } else { self.m.pred(info.pred, &vals) }
            }
            FNode::Not(a) => !self.form(*a, env)?,
            FNode::And(xs) => {
                for &x in xs.iter() {
                    if !self.form(x, env)? {
                        return Some(false);
                    }
                }
                true
            }
            FNode::Or(xs) => {
                for &x in xs.iter() {
                    if self.form(x, env)? {
                        return Some(true);
                    }
                }
                false
            }
            FNode::Imp(a, b) => !self.form(*a, env)? || self.form(*b, env)?,
            FNode::Iff(a, b) => self.form(*a, env)? == self.form(*b, env)?,
        })
    }
}

/// The evaluation of the statements as they are written.
struct Direct<'s> {
    st: &'s Store,
    m: &'s Structure,
    steps: u64,
    limit: u64,
}

impl Direct<'_> {
    fn tick(&mut self) -> Option<()> {
        self.steps += 1;
        (self.steps <= self.limit).then_some(())
    }

    fn term(&mut self, t: &PTerm, env: &[(String, u32)]) -> Option<u32> {
        self.tick()?;
        match t {
            PTerm::Var(x) => env.iter().rev().find(|(y, _)| y == x).map(|&(_, v)| v),
            PTerm::App(f, args) => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.term(a, env)?);
                }
                let sym = self.st.find_sym(f, args.len() as u32, false);
                Some(sym.map_or(0, |f| self.m.func(f, &vals)))
            }
            PTerm::Eps(..) => None,
        }
    }

    fn form(&mut self, f: &PForm, env: &mut Vec<(String, u32)>) -> Option<bool> {
        self.tick()?;
        Some(match f {
            PForm::True => true,
            PForm::False => false,
            PForm::Atom(p, args) => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.term(a, env)?);
                }
                let sym = self.st.find_sym(p, args.len() as u32, true);
                sym.is_some_and(|p| self.m.pred(p, &vals))
            }
            PForm::Eq(a, b) => self.term(a, env)? == self.term(b, env)?,
            PForm::Not(a) => !self.form(a, env)?,
            PForm::And(xs) => {
                for x in xs {
                    if !self.form(x, env)? {
                        return Some(false);
                    }
                }
                true
            }
            PForm::Or(xs) => {
                for x in xs {
                    if self.form(x, env)? {
                        return Some(true);
                    }
                }
                false
            }
            PForm::Imp(a, b) => !self.form(a, env)? || self.form(b, env)?,
            PForm::Iff(a, b) => self.form(a, env)? == self.form(b, env)?,
            PForm::Forall(vars, body) => self.quantified(vars, body, false, env)?,
            PForm::Exists(vars, body) => self.quantified(vars, body, true, env)?,
        })
    }

    /// `? [vars] : f` if `exists`, else `! [vars] : f`, by enumeration.
    fn quantified(
        &mut self,
        vars: &[String],
        f: &PForm,
        exists: bool,
        env: &mut Vec<(String, u32)>,
    ) -> Option<bool> {
        let Some((x, rest)) = vars.split_first() else { return self.form(f, env) };
        for d in 0..self.m.n {
            env.push((x.clone(), d));
            let v = self.quantified(rest, f, exists, env);
            env.pop();
            if v? == exists {
                return Some(exists);
            }
        }
        Some(!exists)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tptp::Statement;
    use std::path::Path;
    use std::sync::Arc;

    fn example(file: &Path) -> Option<(Store, Problem)> {
        let (statements, sorts) = crate::problem::load(file, None, false).ok()?;
        let mut st = Store::new();
        let problem = Problem::new("example".into(), statements, sorts, &mut st).ok()?;
        Some((st, problem))
    }

    fn examples(name: &str) -> (Store, Problem) {
        example(&Path::new(env!("CARGO_MANIFEST_DIR")).join("examples").join(name)).unwrap()
    }

    /// A table for a symbol of the problem.
    fn table<T>(st: &Store, m: &mut FxHashMap<SymId, Vec<T>>, name: &str, arity: u32, pred: bool, t: Vec<T>) {
        m.insert(st.find_sym(name, arity, pred).unwrap(), t);
    }

    /// The structure of a1: p(X) => q(X), a2: p(a), goal: q(b), with
    /// a = 0, b = 1 and p and q true at 0 only.
    #[test]
    fn a_counter_model_passes() {
        let (st, problem) = examples("epr-countersat.p");
        let mut m = Structure { n: 2, ..Structure::default() };
        table(&st, &mut m.funcs, "a", 0, false, vec![0]);
        table(&st, &mut m.funcs, "b", 0, false, vec![1]);
        table(&st, &mut m.preds, "p", 1, true, vec![true, false]);
        table(&st, &mut m.preds, "q", 1, true, vec![true, false]);
        let checked = check(&st, &problem, m.clone()).unwrap();
        assert!(checked.claim(true).contains("the 2 axioms true and the conjecture false"));
        // with q empty, a1 fails
        table(&st, &mut m.preds, "q", 1, true, vec![false, false]);
        let e = check(&st, &problem, m).err().unwrap();
        assert!(e.contains("fails the input of a1"), "{e}");
    }

    /// Every table of every symbol of the problem, on the domain of size
    /// `n`.
    fn all_structures(st: &Store, n: u32) -> Vec<Structure> {
        let mut out = vec![Structure { n, ..Structure::default() }];
        for (f, s) in st.syms.iter().enumerate() {
            let size = (n as usize).pow(s.arity);
            let mut next = Vec::new();
            for m in &out {
                match s.kind {
                    SymKind::Pred if s.name != "=" => {
                        for bits in 0..1u32 << size {
                            let mut m = m.clone();
                            m.preds.insert(f as SymId, (0..size).map(|i| bits >> i & 1 == 1).collect());
                            next.push(m);
                        }
                    }
                    SymKind::Func => {
                        for code in 0..(n as usize).pow(size as u32) {
                            let mut m = m.clone();
                            let t =
                                (0..size).map(|i| (code / (n as usize).pow(i as u32) % n as usize) as u32);
                            m.funcs.insert(f as SymId, t.collect());
                            next.push(m);
                        }
                    }
                    _ => next.push(m.clone()),
                }
            }
            out = next;
        }
        out
    }

    /// The drinker paradox is valid: no structure is a counter-model.
    #[test]
    fn a_theorem_has_no_model() {
        let (st, problem) = examples("drinker.p");
        for n in 1..=2 {
            let all = all_structures(&st, n);
            assert_eq!(all.len(), 1 << (n as usize).pow(1));
            for m in all {
                assert!(check(&st, &problem, m).is_err());
            }
        }
    }

    /// A structure drawn from `seed`, on a domain of size 1 to 3.
    fn random(st: &Store, seed: u64) -> Structure {
        let mut x = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut next = move || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let n = 1 + (next() % 3) as u32;
        let mut m = Structure { n, ..Structure::default() };
        for (f, s) in st.syms.iter().enumerate() {
            let Some(size) = m.table_size(s.arity).filter(|&s| s <= 10_000) else { continue };
            match s.kind {
                SymKind::Pred if s.name != "=" => {
                    m.preds.insert(f as SymId, (0..size).map(|_| next() % 2 == 0).collect());
                }
                SymKind::Func => {
                    m.funcs.insert(f as SymId, (0..size).map(|_| (next() % n as u64) as u32).collect());
                }
                _ => {}
            }
        }
        m
    }

    /// On every example it applies to, the two evaluations agree on every
    /// input formula, in random structures.
    #[test]
    fn the_evaluations_agree() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
        let mut compared = 0;
        let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
        files.sort();
        for file in files.iter().filter(|f| f.extension().is_some_and(|e| e == "p")) {
            let Some((st, problem)) = example(file) else { continue };
            if applies(&problem, &st).is_err() {
                continue;
            }
            for seed in 0..50 {
                let m = random(&st, seed);
                let mut steps = 0;
                let Some(inputs) = input_values(&st, &problem, &m, 200_000, &mut steps) else { continue };
                let mut steps = 0;
                let Some(statements) = statement_values(&st, &problem, &m, 200_000, &mut steps) else {
                    continue;
                };
                for (i, input) in problem.inputs.iter().enumerate() {
                    let direct = match input.role {
                        Role::Conjecture => !input.sources.iter().all(|&k| statements[k]),
                        _ => statements[input.sources[0]],
                    };
                    assert_eq!(inputs[i], direct, "{}: input {i}, seed {seed}", file.display());
                }
                compared += 1;
            }
        }
        assert!(compared > 1000, "{compared}");
    }

    /// Interpreted symbols are refused, plain and quoted names are not.
    #[test]
    fn interpreted_symbols_do_not_apply() {
        let constant = |name: &str| {
            let form = PForm::Atom("p".into(), vec![PTerm::App(name.into(), Vec::new())]);
            let s = Statement {
                name: "s".into(),
                role: Role::Axiom,
                form,
                role_name: "axiom".into(),
                cnf: false,
                file: Arc::from("s"),
                thf: None,
                written: None,
            };
            let mut st = Store::new();
            let problem = Problem::new("s".into(), vec![s], None, &mut st).ok().unwrap();
            applies(&problem, &st)
        };
        for bad in ["+1", "-1.5", "1", "\"a\"", "$sum"] {
            assert!(constant(bad).is_err(), "{bad}");
        }
        for good in ["a", "'Hello world'"] {
            assert!(constant(good).is_ok(), "{good}");
        }
    }
}
