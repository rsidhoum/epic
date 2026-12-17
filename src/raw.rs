//! Epsilon terms written in the input, and the schemas of their types.
//!
//! An epsilon term of the input (`@+[X] : A`, a *raw* term) translates no
//! quantifier: it is a term of the epsilon calculus in its own right, and
//! it may occur anywhere, also outside its own body. A refutation may need
//! the critical formulas `A(t) => A(eps x. A)` of any closed term of its
//! type `eps_k`, also of terms that no input formula has. These critical
//! formulas are exactly the closed instances of the *schema* of the type,
//!
//!   ! [X1..Xn,Y] : (A_k(Y,X1..Xn) => A_k(eps_k(X1..Xn),X1..Xn))
//!
//! where `A_k` is the canonical body of the type and `X1..Xn` are its
//! parameters (one per occurrence, see `crate::store`).
//!
//! So a set of closed formulas is refuted by critical formulas if and only
//! if, together with the schemas of the types of its epsilon terms and of
//! the types of the epsilon terms in their bodies, it is unsatisfiable in
//! first-order logic, the epsilon symbols read as function symbols. One
//! way, by Herbrand's theorem, a refutation uses closed instances of the
//! schemas, which are critical formulas. The other way, a model of the
//! formulas and the schemas gives every epsilon term a value that
//! satisfies its critical formulas: a term of a type with a schema is
//! itself, and any other term is a witness of its body if there is one.
//! This uses that the calculus is intensional and has no equality.
//!
//! The problem therefore gets the schema of each such type as a formula
//! of its own, translated as an axiom is: its quantifiers become the
//! epsilon terms `tx1..txn`, `ty`. The closed formula obtained,
//! `A_k(ty,tx..) => A_k(eps_k(tx..),tx..)`, is itself the critical formula
//! of the closed term `eps_k(tx..)` at the witness `ty`. It is therefore
//! no assumption: `Input::critical` holds that pair, the refutation adds
//! the formula as a critical formula, made by `Store::critical`, and a
//! proof prints it as one. The searches then need to know nothing of raw
//! terms: with the schemas, they read them as plain function terms, and a
//! search that is complete on first-order problems is complete on these.
//!
//! A quantifier in the body of a raw term is an epsilon term of that body
//! (`@+[X] : ! [Z] : r(X,Z)` is `eps x. r(x, eps z. ~r(x,z))`), so its type
//! gets a schema as the types of nested raw terms do.

use crate::store::{FId, FNode, Store, SymKind, TermId, TermNode};
use crate::tptp::{PForm, PTerm, Role, Statement};
use crate::translate;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// The `file` of the schemas that εpic adds: they are no formulas of the
/// problem, and no proof cites them.
pub const EPSILON_TYPES: &str = "epsilon types";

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

/// The schema of type `k` (see the head of the module) as a statement.
fn schema(st: &Store, k: u32) -> Statement {
    let ty = &st.types[k as usize];
    let params: Vec<String> = (1..=ty.nparams).map(|i| format!("X{i}")).collect();
    let vars: Vec<PTerm> = params.iter().map(|x| PTerm::Var(x.clone())).collect();
    let mut w = Writer { st, binders: 0 };
    let at = |w: &mut Writer, x0: PTerm| {
        let mut env = vec![x0];
        env.extend(vars.iter().cloned());
        w.form(ty.body, &env)
    };
    let witness = at(&mut w, PTerm::Var("Y".into()));
    let e = w.epsilon(k, vars.clone());
    let chosen = at(&mut w, e);
    let mut all = params;
    all.push("Y".into());
    Statement {
        name: format!("epic_epsilon_type_{k}"),
        role: Role::Axiom,
        form: PForm::Forall(all, Box::new(PForm::Imp(Box::new(witness), Box::new(chosen)))),
        role_name: "axiom".into(),
        cnf: false,
        file: Arc::from(EPSILON_TYPES),
        thf: None,
        written: None,
    }
}

/// Marks as raw the types of the epsilon terms in the bodies of the raw
/// types. Such a type was made before the type whose body has it, so one
/// pass from the last type reaches them all.
fn mark(st: &mut Store) {
    fn term(st: &Store, t: TermId, seen: &mut FxHashSet<TermId>, out: &mut Vec<u32>) {
        if seen.insert(t) {
            out.extend(st.eps_type(t));
            st.args(t).iter().for_each(|&a| term(st, a, seen, out));
        }
    }
    fn form(st: &Store, f: FId, seen: &mut FxHashSet<TermId>, out: &mut Vec<u32>) {
        match &st.forms[f as usize] {
            FNode::True | FNode::False => {}
            FNode::Atom(a) => st.atoms[*a as usize].args.iter().for_each(|&t| term(st, t, seen, out)),
            FNode::Not(a) => form(st, *a, seen, out),
            FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| form(st, x, seen, out)),
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                form(st, *a, seen, out);
                form(st, *b, seen, out);
            }
        }
    }
    for k in (0..st.types.len()).rev() {
        if st.types[k].raw {
            let mut inside = Vec::new();
            form(st, st.types[k].body, &mut FxHashSet::default(), &mut inside);
            inside.into_iter().for_each(|j| st.types[j as usize].raw = true);
        }
    }
}

/// Adds to `statements` the schema of each raw type of `st`: the types of
/// the epsilon terms written in the statements, already translated, and
/// the types of the epsilon terms in the bodies of those types. Per schema,
/// its place among the statements and the (epsilon term, witness) whose
/// critical formula its translation is.
pub fn schemas(
    st: &mut Store,
    statements: &mut Vec<Statement>,
) -> Result<Vec<(usize, (TermId, TermId))>, String> {
    mark(st);
    // (the translation of a schema makes types, none of them raw)
    let raw: Vec<u32> = (0..st.types.len() as u32).filter(|&k| st.types[k as usize].raw).collect();
    let mut out = Vec::with_capacity(raw.len());
    for k in raw {
        let s = schema(st, k);
        out.push((statements.len(), pair(st, &s, k)?));
        statements.push(s);
    }
    Ok(out)
}

/// The closed epsilon term of type `k` and the witness whose critical
/// formula the schema `s` of the type translates to: the term at the
/// epsilon terms of its parameters, and the epsilon term of `Y`.
fn pair(st: &mut Store, s: &Statement, k: u32) -> Result<(TermId, TermId), String> {
    let (own, _) = translate::open(st, s, None)?;
    let mut closed: FxHashMap<u32, TermId> = FxHashMap::default();
    let mut vals = Vec::with_capacity(own.len());
    for &(v, e) in &own {
        let e = st.subst_term(e, &|x| closed.get(&x).copied(), &mut FxHashMap::default());
        closed.insert(v, e);
        vals.push(e);
    }
    let witness = vals.pop().ok_or("a schema without variables")?;
    let ty = &st.types[k as usize];
    if ty.nparams as usize != vals.len() {
        return Err(format!("the schema of {} has not its parameters", st.syms[ty.sym as usize].name));
    }
    Ok((st.app(ty.sym, vals), witness))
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
        let schemas = problem.statements.iter().filter(|s| &*s.file == EPSILON_TYPES);
        schemas.map(|s| show_formula(&s.form)).collect()
    }

    #[test]
    fn a_type_has_its_schema() {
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
    fn parameters_are_variables_of_the_schema() {
        // the term under the quantifier, and the closed one: one type
        let (_, problem) = problem(&["! [Z] : ~ s(@+[Y] : r(Y, Z))", "s(@+[Y] : r(Y, a))"]);
        assert_eq!(written(&problem), ["(! [X1,Y] : (r(Y,X1) => r((@+[V1] : r(V1,X1)),X1)))"]);
    }

    #[test]
    fn types_in_a_body_have_schemas() {
        // a nested term with the variable of the outer one, which binds
        // the same name, and a closed one: three types
        let (st, problem) = problem(&["p(@+[X] : (q(X, @+[X] : r(X)) & s(@+[Y] : q(X, Y))))"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 3);
        assert_eq!(written(&problem).len(), 3);
        assert!(
            written(&problem).contains(&"(! [X1,Y] : (q(X1,Y) => q(X1,(@+[V1] : q(X1,V1)))))".to_string())
        );
        // a quantifier in a body is an epsilon term of the body
        let (st, problem) = super::tests::problem(&["p(@+[X] : ! [Z] : r(X, Z))"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 2);
        assert_eq!(
            written(&problem),
            [
                "(! [X1,Y] : ((~ r(X1,Y)) => (~ r(X1,(@+[V1] : (~ r(X1,V1)))))))",
                "(! [Y] : (r(Y,(@+[V1] : (~ r(Y,V1)))) => r((@+[V2] : r(V2,(@+[V3] : (~ r(V2,V3))))),\
                 (@+[V4] : (~ r((@+[V2] : r(V2,(@+[V3] : (~ r(V2,V3))))),V4))))))",
            ]
        );
    }

    #[test]
    fn no_schema_without_epsilon_terms() {
        let (st, problem) = problem(&["! [X] : ? [Y] : r(X, Y)", "~ r(a, b)"]);
        assert!(written(&problem).is_empty() && st.types.iter().all(|t| !t.raw));
        assert_eq!(problem.assumptions(), problem.inputs.len());
    }
}
