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
//! The problem therefore gets each schema as a formula that every search
//! reads, made here as the translation of the axiom `! [Z,Y] : ..` would
//! be: its quantifiers become the epsilon terms `tz`, `ty`. The closed
//! formula obtained, `A_k(ty,s') => A_k(eps_k(s'),s')` with `s'` the
//! parameters at `tz`, is itself the critical formula of the closed term
//! `eps_k(s')` at the witness `ty`. It is therefore no assumption:
//! `Input::critical` holds that pair, the refutation adds the formula as a
//! critical formula, made by `Store::critical`, and a proof prints it as
//! one. The searches then need to know nothing of raw terms: with the
//! schemas, they read them as plain function terms, and a search that is
//! complete on first-order problems is complete on these.
//!
//! A schema is made in the store, from the terms as the store has them,
//! and is no statement of the problem: written as text, the epsilon term
//! of a quantifier has its body once per occurrence of its variable, and
//! the terms of nested quantifiers are far too large to write.
//!
//! The epsilon terms `tz`, `ty` of the quantifiers of a schema stand for
//! arbitrary elements: the searches only instantiate them, and no formula
//! has to find them again as the terms of the calculus that they are. So
//! they are made with shared parameters (`Store::epsilon_shared`), though
//! the problem has one parameter per occurrence: with one per occurrence
//! the terms of nested quantifiers grow doubly exponentially with their
//! number (for variables that occur twice each, the term of the second
//! one has 2, 6, 42, 1806, 3263442 parameters), and the schema of a term
//! with five variables could not be made.
//!
//! Why not one schema per type, with a variable for each parameter: a
//! closed subterm of a body is a parameter, one per occurrence, so a type
//! has many of them, and the searches would have to find the values of as
//! many variables. The schema of a term has one variable per variable of
//! the term, and one more: that of a closed term has one.
//!
//! The terms that get a schema are few in the problems met so far, the
//! epsilon terms of the input and of their bodies up to instances. Should
//! there be more than `MAX_TERMS` (instances of another term do not
//! count), or more than `MAX_MET` epsilon terms to read on the way, the
//! problem gets no schema at all and no type is marked as raw
//! (`EpsType::raw`), so that the searches read it as they read a problem
//! before there were schemas, and are not complete on it.

use crate::store::{FId, FNode, Store, TermId, TermNode};
use crate::tptp::Statement;
use crate::translate::{self, Lifted};
use rustc_hash::{FxHashMap, FxHashSet};

/// The schema of an epsilon term (see the head of the module).
pub struct Schema {
    /// The schema as clauses read it: `orig` is the closed formula, the
    /// critical formula of `pair`.
    pub lifted: Lifted,
    /// The closed epsilon term and the witness whose critical formula the
    /// closed schema is: the term at the epsilon terms of its variables,
    /// and the epsilon term of `Y`.
    pub pair: (TermId, TermId),
}

/// The variables of the schemas are numbered from here: away from the
/// canonical variables of the types, and from the variables of the
/// quantifiers of the statements (`crate::translate`).
const FIRST_VARIABLE: u32 = 1 << 28;

/// The most terms that get a schema. A term that is an instance of
/// another one gets none and does not count: a problem may have any
/// number of closed instances of one term under a quantifier.
const MAX_TERMS: usize = 2000;

/// The most epsilon terms read while looking for those, instances
/// included: a bound on the work.
const MAX_MET: usize = 200_000;

/// The schema of the term `p` (see the head of the module), whose
/// variables are `1..=m`; those of the schema are numbered from `first`.
fn schema(st: &mut Store, p: TermId, first: u32) -> Schema {
    let m = variables(st, p);
    // the variables of the term, then `Y`
    let vars: Vec<TermId> = (0..=m).map(|i| st.var(first + i)).collect();
    let term = at(st, p, &vars);
    let witness = st.instantiate_body(term, vars[m as usize]);
    let chosen = st.instantiate_body(term, term);
    let lifted = st.f_imp(witness, chosen);
    // closed as the translation closes the axiom `! [X1..Xm,Y] : lifted`:
    // each variable becomes its epsilon term, inner ones first; these
    // terms have shared parameters
    let mut orig = lifted;
    let mut gvars = Vec::with_capacity(vars.len());
    for v in (first..=first + m).rev() {
        let neg = st.f_not(orig);
        let e = st.epsilon_shared(v, neg, true);
        orig = st.subst1(orig, v, e);
        gvars.push((v, e));
    }
    gvars.reverse();
    // the epsilon term of each variable, at those of the outer ones
    let mut closed: Vec<TermId> = Vec::with_capacity(gvars.len());
    for &(_, e) in &gvars {
        let outer = |v: u32| v.checked_sub(first).and_then(|i| closed.get(i as usize).copied());
        let e = st.subst_term(e, &outer, &mut FxHashMap::default());
        closed.push(e);
    }
    let pair = (at(st, p, &closed), closed[m as usize]);
    Schema { lifted: Lifted { orig, lifted, gvars }, pair }
}

/// The term `p`, whose variables are `1..=m`, at the values `vals` of
/// these variables, in their order.
fn at(st: &mut Store, p: TermId, vals: &[TermId]) -> TermId {
    let env = |v: u32| v.checked_sub(1).and_then(|i| vals.get(i as usize).copied());
    st.subst_term(p, &env, &mut FxHashMap::default())
}

/// The number of variables of a term whose variables are `1..=m`.
fn variables(st: &Store, p: TermId) -> u32 {
    let (mut m, mut seen, mut todo) = (0, FxHashSet::default(), vec![p]);
    while let Some(t) = todo.pop() {
        if st.is_ground(t) || !seen.insert(t) {
            continue;
        }
        match &st.terms[t as usize].node {
            TermNode::Var(v) => m = m.max(*v),
            TermNode::App(_, args) => todo.extend(args.iter().copied()),
        }
    }
    m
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

/// Is `t` the term `p` at some values of the variables of `p`?
fn instance(st: &Store, p: TermId, t: TermId) -> bool {
    /// Those values are added to `values`; `seen`: the pairs of subterms
    /// found to agree so far (terms are shared, and are not read as trees).
    fn at(
        st: &Store,
        p: TermId,
        t: TermId,
        values: &mut FxHashMap<u32, TermId>,
        seen: &mut FxHashSet<(TermId, TermId)>,
    ) -> bool {
        if st.is_ground(p) {
            return p == t;
        }
        match (&st.terms[p as usize].node, &st.terms[t as usize].node) {
            (TermNode::Var(v), _) => *values.entry(*v).or_insert(t) == t,
            (TermNode::App(f, ps), TermNode::App(g, ts)) => {
                f == g
                    && ps.len() == ts.len()
                    && (!seen.insert((p, t)) || ps.iter().zip(ts).all(|(&a, &b)| at(st, a, b, values, seen)))
            }
            _ => false,
        }
    }
    at(st, p, t, &mut FxHashMap::default(), &mut FxHashSet::default())
}

/// The terms among `all` that get a schema (see the head of the module),
/// each with its variables renamed `1..=m`, in the order in which they
/// are met; `all` are the epsilon terms of the statements, `raw` the raw
/// types, to which those of the terms met are added. None if more than
/// `most` terms would get one, or if more than `MAX_MET` terms are met.
fn terms_with_schema(
    st: &mut Store,
    all: &[TermId],
    raw: &mut FxHashSet<u32>,
    most: usize,
) -> Option<Vec<TermId>> {
    // every term met, instances included: the bodies of all are read
    let mut met: Vec<TermId> = Vec::new();
    let mut known = FxHashSet::default();
    loop {
        // a body may have made a type raw: look again at all the terms
        let before = met.len();
        for &t in all {
            if raw.contains(&st.eps_type(t).expect("an epsilon term")) {
                let p = renamed(st, t);
                if known.insert(p) {
                    met.push(p);
                }
            }
        }
        let mut next = before;
        while next < met.len() {
            let p = met[next];
            next += 1;
            if met.len() > MAX_MET {
                return None;
            }
            let y = st.var(variables(st, p) + 1);
            let body = st.instantiate_body(p, y);
            let mut inside = Vec::new();
            epsilon_terms_of(st, body, &mut FxHashSet::default(), &mut inside);
            for t in inside {
                raw.insert(st.eps_type(t).expect("an epsilon term"));
                let q = renamed(st, t);
                if known.insert(q) {
                    met.push(q);
                }
            }
        }
        if met.len() == before {
            break;
        }
    }
    let general = most_general(st, &met, most)?;
    Some(met.into_iter().filter(|t| general.contains(t)).collect())
}

/// The terms among `terms` (with their variables renamed `1..=m`, no two
/// equal) that are instances of no other one; None if there are more than
/// `most`.
fn most_general(st: &Store, terms: &[TermId], most: usize) -> Option<FxHashSet<TermId>> {
    // An instance of a term is larger as a tree, or as large with fewer
    // variables: in this order it comes after the terms more general than
    // it, and is compared with the terms kept so far, of its symbol only.
    let key = |&t: &TermId| (st.terms[t as usize].size, u32::MAX - variables(st, t), t);
    let mut order: Vec<TermId> = terms.to_vec();
    order.sort_by_cached_key(key);
    let head = |t: TermId| match &st.terms[t as usize].node {
        TermNode::App(f, _) => *f,
        TermNode::Var(_) => u32::MAX,
    };
    let mut kept: FxHashMap<u32, Vec<TermId>> = FxHashMap::default();
    let mut count = 0;
    for t in order {
        let same = kept.entry(head(t)).or_default();
        if same.iter().any(|&p| instance(st, p, t)) {
            continue;
        }
        // (sizes saturate: a term may still come before a more general one)
        let n = same.len();
        same.retain(|&p| !instance(st, t, p));
        count -= n - same.len();
        same.push(t);
        count += 1;
        if count > most {
            return None;
        }
    }
    Some(kept.into_values().flatten().collect())
}

/// The schemas of the epsilon terms of `statements`, already translated
/// (see the head of the module); the types of these terms are marked as
/// raw. If too many terms would get one, there are none, no type is raw
/// and the store is left as it was: the searches then read the problem as
/// they read one without schemas.
pub fn schemas(st: &mut Store, statements: &[Statement]) -> Result<Vec<Schema>, String> {
    schemas_of(st, statements, MAX_TERMS)
}

/// `schemas`, for at most `most` terms.
fn schemas_of(st: &mut Store, statements: &[Statement], most: usize) -> Result<Vec<Schema>, String> {
    // made in a copy of the store: that there are too many terms is found
    // once some schemas are made
    let mut copy = st.clone();
    let out = schemas_in(&mut copy, statements, most)?;
    if out.is_some() {
        *st = copy;
    }
    Ok(out.unwrap_or_default())
}

/// `schemas_of`, or none if more than `most` terms would get a schema: the
/// store then keeps what was made.
fn schemas_in(st: &mut Store, statements: &[Statement], most: usize) -> Result<Option<Vec<Schema>>, String> {
    let written = |k: &u32| st.types[*k as usize].written;
    let mut raw: FxHashSet<u32> = (0..st.types.len() as u32).filter(written).collect();
    let mut out: Vec<Schema> = Vec::new();
    let mut first = FIRST_VARIABLE;
    let mut done: Vec<TermId> = Vec::new();
    let (mut all, mut seen) = (Vec::new(), FxHashSet::default());
    for l in &translate::lift(st, statements, None)? {
        epsilon_terms_of(st, l.lifted, &mut seen, &mut all);
        l.gvars.iter().for_each(|&(_, e)| epsilon_terms(st, e, &mut seen, &mut all));
    }
    // The quantifiers of a schema are epsilon terms of new types, so the
    // second turn finds nothing, unless the input has a term of such a
    // type: that term and those quantifiers then get schemas in turn.
    loop {
        let Some(found) = terms_with_schema(st, &all, &mut raw, most) else { return Ok(None) };
        let instance_of = |st: &Store, t: TermId| done.iter().any(|&p| p != t && instance(st, p, t));
        let new: Vec<TermId> =
            found.iter().copied().filter(|&t| !done.contains(&t) && !instance_of(st, t)).collect();
        if new.is_empty() {
            raw.into_iter().for_each(|k| st.types[k as usize].raw = true);
            return Ok(Some(out));
        }
        for &p in &new {
            let s = schema(st, p, first);
            first += s.lifted.gvars.len() as u32;
            epsilon_terms_of(st, s.lifted.lifted, &mut seen, &mut all);
            s.lifted.gvars.iter().for_each(|&(_, e)| epsilon_terms(st, e, &mut seen, &mut all));
            out.push(s);
        }
        done.extend(new);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::problem::Problem;
    use crate::tptp::{Role, formula};
    use std::sync::Arc;

    /// These axioms.
    fn statements(axioms: &[&str]) -> Vec<Statement> {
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
        axioms.iter().enumerate().map(statement).collect()
    }

    /// The problem with these axioms.
    fn problem(axioms: &[&str]) -> (Store, Problem) {
        let mut st = Store::new();
        let problem = Problem::new("test".into(), statements(axioms), None, &mut st).ok().expect("a problem");
        (st, problem)
    }

    /// The schemas of a problem as clauses read them, their variables
    /// named `X1..`, the last one being `Y`; the epsilon symbols are those
    /// of the store.
    fn written(st: &mut Store, problem: &Problem) -> Vec<String> {
        let lifted = problem.lift(st).expect("the lifted formulas");
        let schemas = lifted.iter().zip(&problem.inputs).filter(|(_, i)| i.critical.is_some());
        let mut out = Vec::new();
        for (l, _) in schemas {
            let vars: Vec<u32> = l.gvars.iter().map(|g| g.0).collect();
            let names: Vec<TermId> = (1..=vars.len() as u32).map(|i| st.var(i)).collect();
            let env = |v: u32| vars.iter().position(|&x| x == v).map(|i| names[i]);
            let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
            out.push(st.show_form(f));
        }
        out
    }

    /// The epsilon term of the store that the term `text` is; its
    /// variables must be among `vars`, and are named `X1..` in that order.
    fn term(st: &mut Store, vars: &[&str], text: &str) -> String {
        let names: Vec<String> = vars.iter().map(|v| v.to_string()).collect();
        let s = Statement {
            name: "t".into(),
            role: Role::Axiom,
            form: crate::tptp::PForm::Forall(names, Box::new(formula(&format!("epic_test_term({text})")))),
            role_name: "axiom".into(),
            cnf: false,
            file: Arc::from("test"),
            thf: None,
            written: None,
        };
        let l = translate::lift(st, &[s], None).expect("a formula").pop().unwrap();
        let ids: Vec<u32> = l.gvars.iter().map(|g| g.0).collect();
        let to: Vec<TermId> = (1..=ids.len() as u32).map(|i| st.var(i)).collect();
        let env = |v: u32| ids.iter().position(|&x| x == v).map(|i| to[i]);
        let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
        let shown = st.show_form(f);
        shown.strip_prefix("epic_test_term(").and_then(|s| s.strip_suffix(')')).expect("an atom").to_string()
    }

    #[test]
    fn a_term_has_its_schema() {
        let (mut st, problem) = problem(&["p(@+[X] : ~ (p(X) | q(X)))", "~ p(@+[X] : p(X))"]);
        let e = term(&mut st, &[], "@+[X] : ~ (p(X) | q(X))");
        let d = term(&mut st, &[], "@+[X] : p(X)");
        assert_eq!(
            written(&mut st, &problem),
            [format!("(~(p(X1) | q(X1)) => ~(p({e}) | q({e})))"), format!("(p(X1) => p({d}))")]
        );
        // each schema is the critical formula of its pair, no assumption
        assert_eq!(problem.assumptions(), 2);
        let schemas: Vec<_> = problem.inputs.iter().filter(|i| i.critical.is_some()).collect();
        assert_eq!(schemas.len(), 2);
        for input in schemas {
            let (e, t) = input.critical.unwrap();
            assert_eq!(st.critical(e, t), input.form);
            assert!(input.sources.is_empty());
            assert!(st.types[st.eps_type(e).unwrap() as usize].raw);
            // the witness is the epsilon term of a quantifier
            assert!(!st.types[st.eps_type(t).unwrap() as usize].raw);
        }
        // the clauses read the schemas as the other formulas
        assert_eq!(problem.lift(&mut st).map(|l| l.len()), Some(4));
        // no statement is added, and no strategy leaves a schema out
        assert_eq!(problem.statements.len(), 2);
        let select = crate::sine::Selection { sine: Some(Default::default()), ..Default::default() };
        let using = problem.using(&st, false, false, false, select);
        assert_eq!(using.left_out, [false; 4]);
    }

    #[test]
    fn the_variables_of_a_schema_are_those_of_its_term() {
        // a closed term: its parameters stay as they are
        let (mut st, closed) = problem(&["s(@+[Y] : r(Y, a, f(b)))"]);
        let e = term(&mut st, &[], "@+[Y] : r(Y, a, f(b))");
        assert_eq!(written(&mut st, &closed), [format!("(r(X1,a,f(b)) => r({e},a,f(b)))")]);
        // a term under a quantifier, and an instance of it, which needs
        // no schema of its own
        let (mut st, open) = problem(&["! [Z] : ~ s(@+[Y] : r(Y, Z))", "s(@+[Y] : r(Y, a))"]);
        let e = term(&mut st, &["Z"], "@+[Y] : r(Y, Z)");
        assert_eq!(written(&mut st, &open), [format!("(r(X2,X1) => r({e},X1))")]);
        // One variable at two parameters, under a quantifier of existential
        // force. The epsilon term of that quantifier is a parameter, so it
        // gets a schema, and the term in its body is more general than the
        // one in the formula.
        let (mut st, twice) = problem(&["! [Z] : ? [W] : s(@+[Y] : r(Y, Z, W, Z))"]);
        let inner = term(&mut st, &["Z", "W"], "@+[Y] : r(Y, Z, W, Z)");
        let all = written(&mut st, &twice);
        assert_eq!(all.len(), 2);
        assert!(all[0].starts_with("(s(") && all[0].contains(" => s("), "{}", all[0]);
        assert_eq!(all[1], format!("(r(X3,X1,X2,X1) => r({inner},X1,X2,X1))"));
    }

    #[test]
    fn the_terms_in_a_body_have_schemas() {
        // a nested term with the variable of the outer one, which binds
        // the same name, and a closed one, a parameter: three types
        let (mut st, problem) = problem(&["p(@+[X] : (q(X, @+[X] : r(X)) & s(@+[Y] : q(X, Y))))"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 3);
        let nested = term(&mut st, &["Z"], "@+[Y] : q(Z, Y)");
        let closed = term(&mut st, &[], "@+[X] : r(X)");
        let all = written(&mut st, &problem);
        assert_eq!(all.len(), 3);
        assert!(all.contains(&format!("(q(X1,X2) => q(X1,{nested}))")), "{all:?}");
        assert!(all.contains(&format!("(r(X1) => r({closed}))")), "{all:?}");
        // a quantifier in a body is an epsilon term of the body
        let (mut st, problem) = super::tests::problem(&["p(@+[X] : ! [Z] : r(X, Z))"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 2);
        let quantifier = term(&mut st, &["X"], "@+[Z] : ~ r(X, Z)");
        let all = written(&mut st, &problem);
        assert_eq!(all.len(), 2);
        assert_eq!(all[1], format!("(~r(X1,X2) => ~r(X1,{quantifier}))"));
    }

    #[test]
    fn a_quantifier_of_a_raw_type_has_a_schema() {
        // the epsilon term of the quantifier is the term written in the
        // conjecture: its type is raw, so the quantifier gets a schema
        let (mut st, problem) = problem(&["! [X] : p(X)", "~ p(@+[X] : ~ p(X)) | ~ p(a)"]);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 1);
        let e = term(&mut st, &[], "@+[X] : ~ p(X)");
        assert_eq!(written(&mut st, &problem), [format!("(~p(X1) => ~p({e}))")]);
    }

    #[test]
    fn many_parameters_cost_nothing() {
        // the schema of a closed term has one variable, not one more per
        // parameter of its type
        let (mut st, problem) = problem(&["p(@+[X] : q(X, a, b, c, d, e, f, g, h))"]);
        assert_eq!(written(&mut st, &problem).len(), 1);
        assert_eq!(problem.inputs.iter().filter(|i| i.critical.is_some()).count(), 1);
        assert_eq!(problem.lift(&mut st).unwrap()[1].gvars.len(), 1);
    }

    #[test]
    fn too_many_terms_leave_the_problem_as_it_is() {
        // two terms get a schema: the closed one and the one under the
        // quantifier
        let axioms = statements(&["! [Z] : p(@+[X] : q(X, Z))", "~ p(@+[X] : r(X))"]);
        let mut st = Store::new();
        translate::translate(&mut st, &axioms, None).unwrap();
        let made = (st.terms.len(), st.forms.len(), st.types.len());
        assert!(schemas_of(&mut st, &axioms, 1).unwrap().is_empty());
        // the store has what the translation alone made
        assert_eq!((st.terms.len(), st.forms.len(), st.types.len()), made);
        assert!(st.types.iter().any(|t| t.written) && st.types.iter().all(|t| !t.raw));
        assert_eq!(schemas_of(&mut st, &axioms, 2).unwrap().len(), 2);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 2);
    }

    #[test]
    fn instances_do_not_count() {
        // closed instances of the term under the quantifier, met before it:
        // only that term gets a schema
        let axioms = statements(&["p(@+[X] : q(X, a))", "p(@+[X] : q(X, b))", "! [Z] : p(@+[X] : q(X, Z))"]);
        let mut st = Store::new();
        translate::translate(&mut st, &axioms, None).unwrap();
        let schemas = schemas_of(&mut st, &axioms, 1).unwrap();
        assert_eq!(schemas.len(), 1);
        assert_eq!(st.types.iter().filter(|t| t.raw).count(), 1);
        // the terms that are instances of no other, whatever their order
        let mut st = Store::new();
        let (g, h, f) = (st.sym("g", 2, false), st.sym("h", 1, false), st.sym("f", 1, false));
        let (x, y) = (st.var(1), st.var(2));
        // as trees, d(x) has more nodes than a size can count
        let deep = |st: &mut Store, x: TermId| (0..33).fold(x, |d, _| st.app(g, vec![d, d]));
        let fx = st.app(f, vec![x]);
        let dfx = deep(&mut st, fx);
        let dx = deep(&mut st, x);
        let (hdfx, hdx) = (st.app(h, vec![dfx]), st.app(h, vec![dx]));
        assert_eq!(st.terms[hdfx as usize].size, st.terms[hdx as usize].size);
        let fy = st.app(f, vec![y]);
        let hfy = st.app(h, vec![fy]);
        let general = most_general(&st, &[hdfx, hdx, fx], 2).unwrap();
        assert_eq!(general, [hdx, fx].into_iter().collect());
        assert!(most_general(&st, &[hdfx, hdx, fx, hfy], 2).is_none());
    }

    #[test]
    fn the_quantifiers_of_a_schema_share_their_parameters() {
        // A term with five variables: its schema has six quantifiers. With
        // one parameter per occurrence the epsilon term of the second one
        // would have 3263442 parameters; shared, the term of each has the
        // outer variables as parameters.
        let axiom = "! [A,B,C,D,E] : p(@+[X] : q(X, A, B, C, D, E))";
        let mut plain = Store::new();
        translate::translate(&mut plain, &statements(&[axiom]), None).unwrap();
        let (mut st, problem) = problem(&[axiom]);
        assert!(st.per_occurrence);
        assert!(st.terms.len() - plain.terms.len() < 200, "{} terms", st.terms.len() - plain.terms.len());
        let e = term(&mut st, &["A", "B", "C", "D", "E"], "@+[X] : q(X, A, B, C, D, E)");
        assert_eq!(written(&mut st, &problem), [format!("(q(X6,X1,X2,X3,X4,X5) => q({e},X1,X2,X3,X4,X5))")]);
        let lifted = problem.lift(&mut st).unwrap();
        let schema = &lifted[1];
        assert_eq!(schema.gvars.len(), 6);
        for (i, &(_, t)) in schema.gvars.iter().enumerate() {
            // (for `Y`, the term itself is one more parameter)
            assert_eq!(st.args(t).len(), i + (i == 5) as usize, "{}", st.show_term(t));
        }
        // and the closed schema is the critical formula of its pair
        let (e, t) = problem.inputs[1].critical.unwrap();
        assert_eq!(st.critical(e, t), problem.inputs[1].form);
    }

    #[test]
    fn shared_subterms_are_read_once() {
        // d = g(d', d') thirty times from a variable: a tree of 2^30 leaves
        let mut st = Store::new();
        let (g, f) = (st.sym("g", 2, false), st.sym("f", 1, false));
        let deep = |st: &mut Store, x: TermId| (0..30).fold(x, |d, _| st.app(g, vec![d, d]));
        let (x, y) = (st.var(1), st.var(2));
        let (dx, dy) = (deep(&mut st, x), deep(&mut st, y));
        let fy = st.app(f, vec![y]);
        let dfy = deep(&mut st, fy);
        assert_eq!(variables(&st, dx), 1);
        assert!(instance(&st, dx, dy) && instance(&st, dx, dfy) && !instance(&st, dfy, dy));
        assert_eq!(renamed(&mut st, dy), dx);
    }

    #[test]
    fn a_term_without_its_variable_has_a_schema() {
        // the schema has no epsilon term: its quantifiers must still count
        // parameters as the problem does, one per occurrence
        let (mut st, problem) = problem(&["! [Q] : p(@+[E] : (q(b) | q(Q)))"]);
        assert_eq!(written(&mut st, &problem), ["((q(b) | q(X1)) => (q(b) | q(X1)))"]);
        assert!(st.per_occurrence);
        assert_eq!(problem.lift(&mut st).map(|l| l.len()), Some(2));
    }

    #[test]
    fn no_schema_without_epsilon_terms() {
        let (mut st, problem) = problem(&["! [X] : ? [Y] : r(X, Y)", "~ r(a, b)"]);
        assert!(written(&mut st, &problem).is_empty() && st.types.iter().all(|t| !t.raw));
        assert_eq!(problem.assumptions(), problem.inputs.len());
    }
}
