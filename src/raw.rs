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
//! Why not one schema per type, with a variable for each parameter: a
//! closed subterm of a body is a parameter, and with parameters one per
//! occurrence the epsilon terms of nested quantifiers grow doubly
//! exponentially with their number (for variables that occur twice each,
//! the term of the second one has 2, 6, 42, 1806, 3263442 parameters). A
//! type with five parameters is common, and its schema with six
//! quantifiers cannot be made. The schema of a term has one quantifier per
//! variable of the term, and one more. That can still be too many, for a
//! term with five variables (see `size`): then the problem gets no schema
//! at all and no type is marked as raw (`EpsType::raw`), so that the
//! searches read it as they read a problem before there were schemas, and
//! are not complete on it.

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

/// No schema is made of a term larger than this, as a tree: the problem
/// then has no schema at all.
const MAX_TERM: u32 = 20_000;

/// Nor schemas whose quantifiers would have epsilon terms with more
/// parameters than this, all those of a problem together (see `size`):
/// a parameter costs the store about a hundred bytes.
const MAX_PARAMETERS: f64 = 1e6;

/// Nor with more nodes than this in the bodies of these terms, all
/// together: some tenths of a second.
const MAX_NODES: f64 = 2e7;

/// What making the epsilon term `eps x. f` costs the store when parameters
/// are one per occurrence: the number of its parameters, each a term of
/// its own in the canonical body, and the number of nodes of `f` with `x`,
/// read as a tree, which are visited one by one. Both grow fast: see the
/// head of the module.
fn size(st: &Store, f: FId, x: u32) -> (f64, f64) {
    type Size = (f64, f64);
    /// The size of a term with `x`; none for a term without, a parameter.
    fn term(st: &Store, t: TermId, x: u32, memo: &mut FxHashMap<TermId, Option<Size>>) -> Option<Size> {
        if st.is_ground(t) {
            return None;
        }
        if let Some(&n) = memo.get(&t) {
            return n;
        }
        let n = match &st.terms[t as usize].node {
            TermNode::Var(v) => (*v == x).then_some((0.0, 1.0)),
            TermNode::App(_, args) => {
                let args: Vec<Option<Size>> = args.iter().map(|&a| term(st, a, x, memo)).collect();
                let with = args.iter().any(|a| a.is_some());
                with.then(|| args.iter().fold((0.0, 1.0), |n, a| add(n, a.unwrap_or((1.0, 0.0)))))
            }
        };
        memo.insert(t, n);
        n
    }
    fn add(a: Size, b: Size) -> Size {
        (a.0 + b.0, a.1 + b.1)
    }
    fn form(
        st: &Store,
        f: FId,
        x: u32,
        terms: &mut FxHashMap<TermId, Option<Size>>,
        forms: &mut FxHashMap<FId, Size>,
    ) -> Size {
        if let Some(&n) = forms.get(&f) {
            return n;
        }
        let n = match &st.forms[f as usize] {
            FNode::True | FNode::False => (0.0, 1.0),
            FNode::Atom(a) => {
                let args = st.atoms[*a as usize].args.iter();
                args.fold((0.0, 1.0), |n, &t| add(n, term(st, t, x, terms).unwrap_or((1.0, 0.0))))
            }
            FNode::Not(a) => add((0.0, 1.0), form(st, *a, x, terms, forms)),
            FNode::And(xs) | FNode::Or(xs) => {
                xs.iter().fold((0.0, 1.0), |n, &y| add(n, form(st, y, x, terms, forms)))
            }
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                add((0.0, 1.0), add(form(st, *a, x, terms, forms), form(st, *b, x, terms, forms)))
            }
        };
        forms.insert(f, n);
        n
    }
    form(st, f, x, &mut FxHashMap::default(), &mut FxHashMap::default())
}

/// The schema of the term `p` (see the head of the module), whose
/// variables are `1..=m`; those of the schema are numbered from `first`.
/// None if it is too large: the epsilon terms of its quantifiers have
/// more parameters and nodes than `left`, which then holds what the
/// schema did not use.
fn schema(st: &mut Store, p: TermId, first: u32, left: &mut (f64, f64)) -> Option<Schema> {
    let m = variables(st, p);
    // the variables of the term, then `Y`
    let vars: Vec<TermId> = (0..=m).map(|i| st.var(first + i)).collect();
    let term = at(st, p, &vars);
    let witness = st.instantiate_body(term, vars[m as usize]);
    let chosen = st.instantiate_body(term, term);
    let lifted = st.f_imp(witness, chosen);
    // closed as the translation closes the axiom `! [X1..Xm,Y] : lifted`:
    // each variable becomes its epsilon term, inner ones first
    let mut orig = lifted;
    let mut gvars = Vec::with_capacity(vars.len());
    for v in (first..=first + m).rev() {
        let neg = st.f_not(orig);
        let (parameters, nodes) = size(st, neg, v);
        *left = (left.0 - parameters, left.1 - nodes);
        if left.0 < 0.0 || left.1 < 0.0 {
            return None;
        }
        let e = st.epsilon(v, neg, true);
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
    Some(Schema { lifted: Lifted { orig, lifted, gvars }, pair })
}

/// The term `p`, whose variables are `1..=m`, at the values `vals` of
/// these variables, in their order.
fn at(st: &mut Store, p: TermId, vals: &[TermId]) -> TermId {
    let env = |v: u32| v.checked_sub(1).and_then(|i| vals.get(i as usize).copied());
    st.subst_term(p, &env, &mut FxHashMap::default())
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
/// are added. None if one of them is too large.
fn terms_with_schema(st: &mut Store, all: &[TermId], raw: &mut FxHashSet<u32>) -> Option<Vec<TermId>> {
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
            if st.terms[p as usize].size > MAX_TERM {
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
                    found.push(q);
                }
            }
        }
        if found.len() == before {
            return Some(found);
        }
    }
}

/// The schemas of the epsilon terms of `statements`, already translated
/// (see the head of the module); the types of these terms are marked as
/// raw. If a schema is too large, there are none, no type is raw and the
/// store is left as it was: the searches then read the problem as they
/// read one without schemas.
pub fn schemas(st: &mut Store, statements: &[Statement]) -> Result<Vec<Schema>, String> {
    // made in a copy of the store: a schema that is too large is found
    // only once the terms of its inner quantifiers are made
    let mut copy = st.clone();
    let out = schemas_in(&mut copy, statements)?;
    if out.is_some() {
        *st = copy;
    }
    Ok(out.unwrap_or_default())
}

/// `schemas`, or none if a schema is too large: the store then keeps
/// what was made.
fn schemas_in(st: &mut Store, statements: &[Statement]) -> Result<Option<Vec<Schema>>, String> {
    let written = |k: &u32| st.types[*k as usize].written;
    let mut raw: FxHashSet<u32> = (0..st.types.len() as u32).filter(written).collect();
    let mut out: Vec<Schema> = Vec::new();
    let (mut first, mut left) = (FIRST_VARIABLE, (MAX_PARAMETERS, MAX_NODES));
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
        let Some(found) = terms_with_schema(st, &all, &mut raw) else { return Ok(None) };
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
            return Ok(Some(out));
        }
        for &p in &new {
            let Some(s) = schema(st, p, first, &mut left) else { return Ok(None) };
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
        // the schema of the type, with a variable per parameter, could
        // not be made
        let (mut st, problem) = problem(&["p(@+[X] : q(X, a, b, c, d, e, f, g, h))"]);
        assert_eq!(written(&mut st, &problem).len(), 1);
        assert_eq!(problem.inputs.iter().filter(|i| i.critical.is_some()).count(), 1);
    }

    #[test]
    fn a_schema_too_large_leaves_the_problem_as_it_is() {
        let (mut st, problem) = problem(&["! [A,B,C,D,E] : p(@+[X] : q(X, A, B, C, D, E))", "~ p(c)"]);
        // the store has what the translation alone makes
        let mut plain = Store::new();
        translate::translate(&mut plain, &problem.statements, None).unwrap();
        assert_eq!((st.terms.len(), st.types.len()), (plain.terms.len(), plain.types.len()));
        assert!(written(&mut st, &problem).is_empty());
        assert_eq!(problem.assumptions(), problem.inputs.len());
        assert!(st.types.iter().any(|t| t.written) && st.types.iter().all(|t| !t.raw));
        // with one variable less it is made
        let (mut st, problem) = super::tests::problem(&["! [A,B,C,D] : p(@+[X] : q(X, A, B, C, D))"]);
        assert_eq!(written(&mut st, &problem).len(), 1);
        assert!(st.types.iter().any(|t| t.raw));
    }

    #[test]
    fn the_size_of_the_terms_of_nested_quantifiers() {
        // `! [A..] : p(A,A,..)`, each variable twice: the sizes of the
        // epsilon terms of its variables, the last one first, up to the
        // first one that is too large
        let sizes = |n: usize| -> Vec<(f64, f64)> {
            let mut st = Store::new();
            st.per_occurrence = true;
            let p = st.sym("p", 2 * n as u32, true);
            let vars: Vec<TermId> = (0..n as u32).flat_map(|i| [st.var(i + 1), st.var(i + 1)]).collect();
            let atom = st.atom(p, vars);
            let mut f = st.f_atom(atom);
            let mut out = Vec::new();
            for v in (1..=n as u32).rev() {
                let neg = st.f_not(f);
                let (parameters, nodes) = size(&st, neg, v);
                out.push((parameters, nodes));
                if parameters > MAX_PARAMETERS || nodes > MAX_NODES {
                    break;
                }
                let e = st.epsilon(v, neg, true);
                // what the term has
                assert_eq!(st.args(e).len() as f64, parameters);
                f = st.subst1(f, v, e);
            }
            out
        };
        // the term of the second variable has the most parameters; the
        // nodes are those above them, and they are all there are when
        // the term is closed
        assert_eq!(sizes(1), [(0.0, 4.0)]);
        assert_eq!(sizes(2), [(2.0, 4.0), (0.0, 10.0)]);
        assert_eq!(sizes(3).iter().map(|s| s.0).collect::<Vec<_>>(), [4.0, 6.0, 0.0]);
        assert_eq!(sizes(4).iter().map(|s| s.0).collect::<Vec<_>>(), [6.0, 12.0, 42.0, 0.0]);
        assert_eq!(sizes(5).iter().map(|s| s.0).collect::<Vec<_>>(), [8.0, 18.0, 84.0, 1806.0, 0.0]);
        assert!(sizes(5).iter().all(|s| s.1 <= MAX_NODES));
        // with six variables the term of the second one is too large
        assert_eq!(sizes(6).len(), 5);
        assert_eq!(sizes(6)[4].0, 3263442.0);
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
