//! Epsilon terms written in the input, and their schemas.
//!
//! An epsilon term of the input (`@+[X] : A`, a *raw* term) translates no
//! quantifier: it is a term of the epsilon calculus in its own right, and
//! it may occur anywhere, also outside its own body. Under a quantifier
//! its parameters have variables, and a refutation may need the critical
//! formulas `A(t) => A(eps x. A)` of terms that no input formula has. For
//! a term `eps_k(s)` of type `eps_k`, whose parameters `s` are terms over
//! the variables `Z`, these critical formulas are exactly the closed
//! instances of the *schema* of the term,
//!
//!   ! [Z,Y] : (A_k(Y,s) => A_k(eps_k(s),s))
//!
//! where `A_k` is the canonical body of the type (its parameters are one
//! per occurrence, see `crate::store`).
//!
//! The terms that get a schema are the least set with
//!
//! - the epsilon terms of a raw type in the formulas as clauses read them
//!   (`translate::lift`: the variables of universal force are free, and
//!   they are the variables `Z`), and among the epsilon terms that those
//!   variables stand for;
//! - the epsilon terms in the body of such a term `eps_k(s)` at a new
//!   variable, `A_k(Y,s)`: nested terms and terms of the parameters. Their
//!   types are raw too.
//!
//! The raw types are, to begin with, those of the epsilon terms written in
//! the input. So a quantifier in the body of a raw term, which is an
//! epsilon term of that body (`@+[X] : ! [Z] : r(X,Z)` is
//! `eps x. r(x, eps z. ~r(x,z))`), gets a schema as a nested raw term
//! does. A term that is an instance of another needs no schema of its own.
//!
//! A set of closed formulas is refuted by critical formulas if and only
//! if, together with these schemas, it is unsatisfiable in first-order
//! logic, the epsilon symbols read as function symbols. One way, by
//! Herbrand's theorem, a refutation uses closed instances of the schemas,
//! which are critical formulas. The other way, a Herbrand model of the
//! formulas and the schemas gives every closed epsilon term a value that
//! satisfies its critical formulas: an instance of a term with a schema
//! is itself, and any other term is a witness of its body if there is
//! one. The formulas hold with these values: the terms of a raw type in
//! them are instances of terms with a schema, and the epsilon term of a
//! quantifier is one of those or a witness. This uses that the calculus
//! is intensional and has no equality.
//!
//! The problem therefore gets each schema as a formula of its own,
//! translated as an axiom is: its quantifiers become the epsilon terms
//! `tz`, `ty`. The closed formula obtained, `A_k(ty,s') => A_k(eps_k(s'),s')`
//! with `s'` the parameters at `tz`, is itself the critical formula of the
//! closed term `eps_k(s')` at the witness `ty`. It is therefore no
//! assumption: `Input::critical` holds that pair, the refutation adds the
//! formula as a critical formula, made by `Store::critical`, and a proof
//! prints it as one. The searches then need to know nothing of raw terms:
//! with the schemas, they read them as plain function terms, and a search
//! that is complete on first-order problems is complete on these.
//!
//! Why not one schema per type, with a variable for each parameter: a
//! closed subterm of a body is a parameter, and with parameters one per
//! occurrence the translation of a formula grows doubly exponentially
//! with the number of its nested quantifiers (see `parameters`). A type
//! with five parameters is common, and its schema with six quantifiers
//! cannot be translated. The schema of a term has one quantifier per
//! variable of the term, and one more. That can still be too many, for a
//! term with five variables: then the problem gets no schema at all and
//! no type is marked as raw (`EpsType::raw`), so that the searches read it
//! as they read a problem before there were schemas, and are not complete
//! on it.

use crate::store::{FId, FNode, Store, SymKind, TermId, TermNode};
use crate::tptp::{PForm, PTerm, Role, Statement};
use crate::translate::{self, Lifted};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// The `file` of the schemas that εpic adds: they are no formulas of the
/// problem, and no proof cites them.
pub const EPSILON_TERMS: &str = "epsilon terms";

/// Writes store terms and formulas back as parsed ones, where an epsilon
/// term is written with its body. Each binder gets a name of its own (a
/// term written once may stand in several places).
struct Writer<'a> {
    st: &'a Store,
    binders: usize,
}

impl Writer<'_> {
    /// The term `t`, where `env[i]` stands for the variable `i`.
    fn term(&mut self, t: TermId, env: &[PTerm]) -> PTerm {
        let st = self.st;
        match &st.terms[t as usize].node {
            TermNode::Var(v) => env[*v as usize].clone(),
            TermNode::App(f, args) => {
                let args: Vec<PTerm> = args.iter().map(|&a| self.term(a, env)).collect();
                match st.syms[*f as usize].kind {
                    SymKind::Eps(k) => self.epsilon(k, args),
                    _ => PTerm::App(st.syms[*f as usize].name.clone(), args),
                }
            }
        }
    }

    /// The epsilon term of type `k` with the parameters `params`.
    fn epsilon(&mut self, k: u32, params: Vec<PTerm>) -> PTerm {
        self.binders += 1;
        let x = format!("V{}", self.binders);
        let mut env = vec![PTerm::Var(x.clone())];
        env.extend(params);
        let body = self.form(self.st.types[k as usize].body, &env);
        PTerm::Eps(x, Box::new(body))
    }

    fn form(&mut self, f: FId, env: &[PTerm]) -> PForm {
        let st = self.st;
        match &st.forms[f as usize] {
            FNode::True => PForm::True,
            FNode::False => PForm::False,
            FNode::Atom(a) => {
                let atom = &st.atoms[*a as usize];
                let mut args: Vec<PTerm> = atom.args.iter().map(|&t| self.term(t, env)).collect();
                let name = &st.syms[atom.pred as usize].name;
                if name == "=" && args.len() == 2 {
                    let b = args.pop().unwrap();
                    PForm::Eq(args.pop().unwrap(), b)
                } else {
                    PForm::Atom(name.clone(), args)
                }
            }
            FNode::Not(a) => PForm::Not(Box::new(self.form(*a, env))),
            FNode::And(xs) => PForm::And(xs.iter().map(|&x| self.form(x, env)).collect()),
            FNode::Or(xs) => PForm::Or(xs.iter().map(|&x| self.form(x, env)).collect()),
            FNode::Imp(a, b) => PForm::Imp(Box::new(self.form(*a, env)), Box::new(self.form(*b, env))),
            FNode::Iff(a, b) => PForm::Iff(Box::new(self.form(*a, env)), Box::new(self.form(*b, env))),
        }
    }
}

/// The schema of the term `p` (see the head of the module) as a
/// statement, the `n`-th one. The variables of `p` are `1..=m`.
fn schema(st: &Store, p: TermId, n: usize) -> Statement {
    let k = st.eps_type(p).expect("an epsilon term");
    let names: Vec<String> = (1..=variables(st, p)).map(|i| format!("X{i}")).collect();
    // (a term with a schema has no variable 0)
    let mut env = vec![PTerm::Var("Y".into())];
    env.extend(names.iter().map(|x| PTerm::Var(x.clone())));
    let mut w = Writer { st, binders: 0 };
    let params: Vec<PTerm> = st.args(p).iter().map(|&a| w.term(a, &env)).collect();
    let body = st.types[k as usize].body;
    let at = |w: &mut Writer, x0: PTerm| {
        let mut env = vec![x0];
        env.extend(params.iter().cloned());
        w.form(body, &env)
    };
    let witness = at(&mut w, PTerm::Var("Y".into()));
    let e = w.epsilon(k, params.clone());
    let chosen = at(&mut w, e);
    let mut all = names;
    all.push("Y".into());
    Statement {
        name: format!("epic_epsilon_schema_{n}"),
        role: Role::Axiom,
        form: PForm::Forall(all, Box::new(PForm::Imp(Box::new(witness), Box::new(chosen)))),
        role_name: "axiom".into(),
        cnf: false,
        file: Arc::from(EPSILON_TERMS),
        thf: None,
        written: None,
    }
}

/// The number of variables of a term whose variables are `1..=m`.
fn variables(st: &Store, p: TermId) -> u32 {
    let mut next = 1;
    st.max_var(p, &mut next);
    next - 1
}

/// Adds to `out` the epsilon terms among the subterms of `t`.
fn epsilon_terms(st: &Store, t: TermId, seen: &mut FxHashSet<TermId>, out: &mut Vec<TermId>) {
    if seen.insert(t) {
        if st.eps_type(t).is_some() {
            out.push(t);
        }
        st.args(t).iter().for_each(|&a| epsilon_terms(st, a, seen, out));
    }
}

/// Adds to `out` the epsilon terms among the subterms of the terms of `f`.
fn epsilon_terms_of(st: &Store, f: FId, seen: &mut FxHashSet<TermId>, out: &mut Vec<TermId>) {
    match &st.forms[f as usize] {
        FNode::True | FNode::False => {}
        FNode::Atom(a) => st.atoms[*a as usize].args.iter().for_each(|&t| epsilon_terms(st, t, seen, out)),
        FNode::Not(a) => epsilon_terms_of(st, *a, seen, out),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| epsilon_terms_of(st, x, seen, out)),
        FNode::Imp(a, b) | FNode::Iff(a, b) => {
            epsilon_terms_of(st, *a, seen, out);
            epsilon_terms_of(st, *b, seen, out);
        }
    }
}

/// The term `t` with its variables renamed `1..=m`, in the order in which
/// they are first met: two terms equal up to the names of their variables
/// become the same term.
fn renamed(st: &mut Store, t: TermId) -> TermId {
    fn vars(st: &Store, t: TermId, seen: &mut FxHashSet<TermId>, out: &mut Vec<u32>) {
        if st.is_ground(t) || !seen.insert(t) {
            return;
        }
        match &st.terms[t as usize].node {
            TermNode::Var(v) => out.push(*v),
            TermNode::App(_, args) => args.iter().for_each(|&a| vars(st, a, seen, out)),
        }
    }
    let mut old = Vec::new();
    vars(st, t, &mut FxHashSet::default(), &mut old);
    let new: Vec<TermId> = (1..=old.len() as u32).map(|i| st.var(i)).collect();
    let env = |v: u32| old.iter().position(|&x| x == v).map(|i| new[i]);
    st.subst_term(t, &env, &mut FxHashMap::default())
}

/// Is `t` the term `p` at some values of the variables of `p`? Those
/// values are added to `values`.
fn instance(st: &Store, p: TermId, t: TermId, values: &mut FxHashMap<u32, TermId>) -> bool {
    if st.is_ground(p) {
        return p == t;
    }
    match (&st.terms[p as usize].node, &st.terms[t as usize].node) {
        (TermNode::Var(v), _) => *values.entry(*v).or_insert(t) == t,
        (TermNode::App(f, ps), TermNode::App(g, ts)) => {
            f == g && ps.len() == ts.len() && ps.iter().zip(ts).all(|(&a, &b)| instance(st, a, b, values))
        }
        _ => false,
    }
}

/// The terms among `all` that get a schema (see the head of the module),
/// each with its variables renamed `1..=m`; `all` are the epsilon terms of
/// the statements, `raw` the raw types, to which those of the terms found
/// are added.
fn terms_with_schema(st: &mut Store, all: &[TermId], raw: &mut FxHashSet<u32>) -> Vec<TermId> {
    let mut found: Vec<TermId> = Vec::new();
    let mut known = FxHashSet::default();
    loop {
        // a body may have made a type raw: look again at all the terms
        let before = found.len();
        for &t in all {
            if raw.contains(&st.eps_type(t).expect("an epsilon term")) {
                let p = renamed(st, t);
                if known.insert(p) {
                    found.push(p);
                }
            }
        }
        let mut next = before;
        while next < found.len() {
            let p = found[next];
            next += 1;
            let y = st.var(variables(st, p) + 1);
            let body = st.instantiate_body(p, y);
            let mut inside = Vec::new();
            epsilon_terms_of(st, body, &mut FxHashSet::default(), &mut inside);
            for t in inside {
                raw.insert(st.eps_type(t).expect("an epsilon term"));
                let q = renamed(st, t);
                if known.insert(q) {
                    found.push(q);
                }
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

/// The schemas whose quantifiers would have epsilon terms with more
/// parameters than this are not translated: see `parameters`.
const MAX_PARAMETERS: f64 = 5000.0;

/// An upper bound of the number of parameters of the epsilon term of a
/// quantifier of `! [vars] : matrix`, the largest one. The parameters of
/// the term of a variable are the occurrences of the outer variables in
/// the matrix, where each inner variable is its own epsilon term, which
/// has them as parameters again. So the number grows fast: for variables
/// that occur twice each, 2, 6, 42, 1806, 3263442 per outer variable.
fn parameters(vars: &[String], matrix: &PForm) -> f64 {
    fn term(t: &PTerm, vars: &[String], count: &mut [f64]) {
        match t {
            PTerm::Var(x) => vars.iter().position(|v| v == x).into_iter().for_each(|i| count[i] += 1.0),
            PTerm::App(_, args) => args.iter().for_each(|a| term(a, vars, count)),
            PTerm::Eps(_, body) => form(body, vars, count),
        }
    }
    fn form(f: &PForm, vars: &[String], count: &mut [f64]) {
        match f {
            PForm::True | PForm::False => {}
            PForm::Atom(_, args) => args.iter().for_each(|a| term(a, vars, count)),
            PForm::Eq(a, b) => {
                term(a, vars, count);
                term(b, vars, count);
            }
            PForm::Not(a) | PForm::Forall(_, a) | PForm::Exists(_, a) => form(a, vars, count),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| form(x, vars, count)),
            PForm::Imp(a, b) | PForm::Iff(a, b) => {
                form(a, vars, count);
                form(b, vars, count);
            }
        }
    }
    let n = vars.len();
    let mut count = vec![0.0; n];
    form(matrix, vars, &mut count);
    // of[l][j]: the occurrences of the variable j in the term of l
    let mut of = vec![vec![0.0; n]; n];
    let mut largest: f64 = 0.0;
    for l in (0..n).rev() {
        // inner[m][j]: the same in the term of m, where the variables
        // between l and m are their terms
        let mut inner = vec![vec![0.0; n]; n];
        for m in l + 1..n {
            for j in 0..l {
                let through: f64 = (l + 1..m).map(|q| of[m][q] * inner[q][j]).sum();
                inner[m][j] = of[m][j] + through;
            }
        }
        for j in 0..l {
            let through: f64 = (l + 1..n).map(|m| count[m] * inner[m][j]).sum();
            of[l][j] = count[j] + through;
        }
        largest = largest.max(of[l].iter().sum());
    }
    largest
}

/// Adds to `statements`, already translated, the schemas of their epsilon
/// terms (see the head of the module), and marks the types of these terms
/// as raw. Per schema, its place among the statements and the (epsilon
/// term, witness) whose critical formula its translation is. If a schema
/// is too large to be translated, there are none, and no type is raw: the
/// searches then read the problem as they read one without schemas.
pub fn schemas(
    st: &mut Store,
    statements: &mut Vec<Statement>,
) -> Result<Vec<(usize, (TermId, TermId))>, String> {
    let given = statements.len();
    let written = |k: &u32| st.types[*k as usize].written;
    let mut raw: FxHashSet<u32> = (0..st.types.len() as u32).filter(written).collect();
    let mut out = Vec::new();
    let mut done: Vec<TermId> = Vec::new();
    let (mut all, mut seen) = (Vec::new(), FxHashSet::default());
    let mut lifted = translate::lift(st, statements, None)?;
    // The quantifiers of a schema are epsilon terms of new types, so the
    // second turn finds nothing, unless the input has a term of such a
    // type: that term and those quantifiers then get schemas in turn.
    loop {
        for l in &lifted {
            epsilon_terms_of(st, l.lifted, &mut seen, &mut all);
            l.gvars.iter().for_each(|&(_, e)| epsilon_terms(st, e, &mut seen, &mut all));
        }
        let found = terms_with_schema(st, &all, &mut raw);
        let instance_of = |st: &Store, t: TermId, terms: &[TermId]| {
            terms.iter().any(|&p| p != t && instance(st, p, t, &mut FxHashMap::default()))
        };
        let new: Vec<TermId> = found
            .iter()
            .copied()
            .filter(|&t| !done.contains(&t) && !instance_of(st, t, &found) && !instance_of(st, t, &done))
            .collect();
        if new.is_empty() {
            raw.into_iter().for_each(|k| st.types[k as usize].raw = true);
            return Ok(out);
        }
        let from = statements.len();
        for &p in &new {
            let s = schema(st, p, statements.len() - given);
            let PForm::Forall(vars, matrix) = &s.form else { unreachable!("a schema has variables") };
            if parameters(vars, matrix) > MAX_PARAMETERS {
                statements.truncate(given);
                return Ok(Vec::new());
            }
            statements.push(s);
        }
        lifted = translate::lift(st, &statements[from..], None)?;
        for (i, (l, &p)) in lifted.iter().zip(&new).enumerate() {
            out.push((from + i, pair(st, l, p)?));
        }
        done.extend(new);
    }
}

/// The closed epsilon term and the witness whose critical formula the
/// schema `s` of the term `p` translates to: `p` at the epsilon terms of
/// its variables, and the epsilon term of `Y`.
fn pair(st: &mut Store, s: &Lifted, p: TermId) -> Result<(TermId, TermId), String> {
    let mut closed: FxHashMap<u32, TermId> = FxHashMap::default();
    let mut vals = Vec::with_capacity(s.gvars.len());
    for &(v, e) in &s.gvars {
        let e = st.subst_term(e, &|x| closed.get(&x).copied(), &mut FxHashMap::default());
        closed.insert(v, e);
        vals.push(e);
    }
    let witness = vals.pop().ok_or("a schema without variables")?;
    if variables(st, p) as usize != vals.len() {
        return Err("a schema has not the variables of its term".into());
    }
    let env = |v: u32| v.checked_sub(1).and_then(|i| vals.get(i as usize).copied());
    Ok((st.subst_term(p, &env, &mut FxHashMap::default()), witness))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::problem::Problem;
    use crate::tptp::{formula, show_formula};

    /// The problem with these axioms.
    fn problem(axioms: &[&str]) -> (Store, Problem) {
        let statement = |(k, a): (usize, &&str)| Statement {
            name: format!("a{k}"),
            role: Role::Axiom,
            form: formula(a),
            role_name: "axiom".into(),
            cnf: false,
            file: Arc::from("test"),
            thf: None,
            written: None,
        };
        let statements = axioms.iter().enumerate().map(statement).collect();
        let mut st = Store::new();
        let problem = Problem::new("test".into(), statements, None, &mut st).ok().expect("a problem");
        (st, problem)
    }

    /// The schemas of a problem, as written.
    fn written(problem: &Problem) -> Vec<String> {
        let schemas = problem.statements.iter().filter(|s| &*s.file == EPSILON_TERMS);
        schemas.map(|s| show_formula(&s.form)).collect()
    }

    #[test]
    fn a_term_has_its_schema() {
        let (mut st, problem) = problem(&["p(@+[X] : ~ (p(X) | q(X)))", "~ p(@+[X] : p(X))"]);
        assert_eq!(
            written(&problem),
            [
                "(! [Y] : ((~ (p(Y) | q(Y))) => (~ (p((@+[V1] : (~ (p(V1) | q(V1))))) | q((@+[V1] : (~ (p(V1) | q(V1)))))))))",
                "(! [Y] : (p(Y) => p((@+[V1] : p(V1)))))",
            ]
        );
        // each schema is the critical formula of its pair, no assumption
        assert_eq!(problem.assumptions(), 2);
        let schemas: Vec<_> = problem.inputs.iter().filter(|i| i.critical.is_some()).collect();
        assert_eq!(schemas.len(), 2);
        for input in schemas {
            let (e, t) = input.critical.unwrap();
            assert_eq!(st.critical(e, t), input.form);
            assert!(st.types[st.eps_type(e).unwrap() as usize].raw);
            // the witness is the epsilon term of a quantifier
            assert!(!st.types[st.eps_type(t).unwrap() as usize].raw);
        }
        // the clauses read the schemas as the other formulas
        assert_eq!(problem.lift(&mut st).map(|l| l.len()), Some(4));
    }

    #[test]
    fn the_variables_of_a_schema_are_those_of_its_term() {
        // a closed term: its parameters stay as they are
        let (_, closed) = problem(&["s(@+[Y] : r(Y, a, f(b)))"]);
        assert_eq!(written(&closed), ["(! [Y] : (r(Y,a,f(b)) => r((@+[V1] : r(V1,a,f(b))),a,f(b))))"]);
        // a term under a quantifier, and an instance of it, which needs
        // no schema of its own
        let (_, open) = problem(&["! [Z] : ~ s(@+[Y] : r(Y, Z))", "s(@+[Y] : r(Y, a))"]);
        assert_eq!(written(&open), ["(! [X1,Y] : (r(Y,X1) => r((@+[V1] : r(V1,X1)),X1)))"]);
        // One variable at two parameters, under a quantifier of existential
        // force. The epsilon term of that quantifier is a parameter, so it
        // gets a schema, and the term in its body is more general than the
        // one in the formula.
        let (_, twice) = problem(&["! [Z] : ? [W] : s(@+[Y] : r(Y, Z, W, Z))"]);
        assert_eq!(
            written(&twice),
            [
                "(! [X1,Y] : (s((@+[V1] : r(V1,X1,Y,X1))) => \
                 s((@+[V4] : r(V4,X1,(@+[V2] : s((@+[V3] : r(V3,X1,V2,X1)))),X1)))))",
                "(! [X1,X2,Y] : (r(Y,X1,X2,X1) => r((@+[V1] : r(V1,X1,X2,X1)),X1,X2,X1)))",
            ]
        );
    }

    #[test]
    fn the_terms_in_a_body_have_schemas() {
        // a nested term with the variable of the outer one, which binds
        // the same name, and a closed one, a parameter: three types
        let (st, problem) = problem(&["p(@+[X] : (q(X, @+[X] : r(X)) & s(@+[Y] : q(X, Y))))"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 3);
        assert_eq!(written(&problem).len(), 3);
        assert!(
            written(&problem).contains(&"(! [X1,Y] : (q(X1,Y) => q(X1,(@+[V1] : q(X1,V1)))))".to_string())
        );
        assert!(written(&problem).contains(&"(! [Y] : (r(Y) => r((@+[V1] : r(V1)))))".to_string()));
        // a quantifier in a body is an epsilon term of the body
        let (st, problem) = super::tests::problem(&["p(@+[X] : ! [Z] : r(X, Z))"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 2);
        assert_eq!(
            written(&problem),
            [
                "(! [Y] : (r(Y,(@+[V1] : (~ r(Y,V1)))) => r((@+[V2] : r(V2,(@+[V3] : (~ r(V2,V3))))),\
                 (@+[V4] : (~ r((@+[V2] : r(V2,(@+[V3] : (~ r(V2,V3))))),V4))))))",
                "(! [X1,Y] : ((~ r(X1,Y)) => (~ r(X1,(@+[V1] : (~ r(X1,V1)))))))",
            ]
        );
    }

    #[test]
    fn a_quantifier_of_a_raw_type_has_a_schema() {
        // the epsilon term of the quantifier is the term written in the
        // conjecture: its type is raw, so the quantifier gets a schema
        let (st, problem) = problem(&["! [X] : p(X)", "~ p(@+[X] : ~ p(X)) | ~ p(a)"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 1);
        assert_eq!(written(&problem), ["(! [Y] : ((~ p(Y)) => (~ p((@+[V1] : (~ p(V1)))))))"]);
    }

    #[test]
    fn many_parameters_cost_nothing() {
        // the schema of the type, with a variable per parameter, could
        // not be translated
        let (_, problem) = problem(&["p(@+[X] : q(X, a, b, c, d, e, f, g, h))"]);
        assert_eq!(written(&problem).len(), 1);
        assert_eq!(problem.inputs.iter().filter(|i| i.critical.is_some()).count(), 1);
    }

    #[test]
    fn a_schema_too_large_leaves_the_problem_as_it_is() {
        let (st, problem) = problem(&["! [A,B,C,D,E] : p(@+[X] : q(X, A, B, C, D, E))", "~ p(c)"]);
        assert!(written(&problem).is_empty() && problem.statements.len() == 2);
        assert_eq!(problem.assumptions(), problem.inputs.len());
        assert!(st.types.iter().any(|t| t.written) && st.types.iter().all(|t| !t.raw));
        // with one variable less it is translated
        let (st, problem) = super::tests::problem(&["! [A,B,C,D] : p(@+[X] : q(X, A, B, C, D))"]);
        assert_eq!(written(&problem).len(), 1);
        assert!(st.types.iter().any(|t| t.raw));
    }

    #[test]
    fn the_parameters_of_nested_quantifiers() {
        let vars = |n: usize| -> Vec<String> { "ABCDEF"[..n].chars().map(String::from).collect() };
        let twice = |n: usize| {
            let args: Vec<String> = vars(n).iter().map(|x| format!("{x},{x}")).collect();
            formula(&format!("p({})", args.join(",")))
        };
        // the term of the second variable has the most
        assert_eq!(parameters(&vars(1), &twice(1)), 0.0);
        assert_eq!(parameters(&vars(2), &twice(2)), 2.0);
        assert_eq!(parameters(&vars(3), &twice(3)), 6.0);
        assert_eq!(parameters(&vars(4), &twice(4)), 42.0);
        assert_eq!(parameters(&vars(5), &twice(5)), 1806.0);
        assert_eq!(parameters(&vars(6), &twice(6)), 3263442.0);
    }

    #[test]
    fn a_term_without_its_variable_has_a_schema() {
        // the schema has no epsilon term: its translation must still count
        // parameters as the problem does, one per occurrence
        let (mut st, problem) = problem(&["! [Q] : p(@+[E] : (q(b) | q(Q)))"]);
        assert_eq!(written(&problem), ["(! [X1,Y] : ((q(b) | q(X1)) => (q(b) | q(X1))))"]);
        assert!(st.per_occurrence);
        assert_eq!(problem.lift(&mut st).map(|l| l.len()), Some(2));
    }

    #[test]
    fn no_schema_without_epsilon_terms() {
        let (st, problem) = problem(&["! [X] : ? [Y] : r(X, Y)", "~ r(a, b)"]);
        assert!(written(&problem).is_empty() && st.types.iter().all(|t| !t.raw));
        assert_eq!(problem.assumptions(), problem.inputs.len());
    }
}
