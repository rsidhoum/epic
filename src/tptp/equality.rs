//! Equality, as an ordinary predicate with its axioms.

use super::{PForm, PTerm, Role, Statement, show_formula};
use rustc_hash::FxHashMap;
use std::sync::Arc;

/// The `file` of the equality axioms that εpic adds: a proof cites them as
/// `THEORY_EQUALITY`.
pub const EQUALITY_AXIOMS: &str = "equality axioms";

/// The source of a formula valid in logic with equality, an axiom of
/// equality or an equality lemma, as a leaf of a proof: an internal source
/// of the theory of equality, `introduced(<intro_type>,<useful_info>,
/// <parents>)` in the TPTP syntax.
pub const THEORY_EQUALITY: &str = "introduced(theory,[theory(equality)],[])";

/// Does any statement use equality?
pub fn uses_equality(statements: &[Statement]) -> bool {
    fn term(t: &PTerm) -> bool {
        match t {
            PTerm::Var(_) => false,
            PTerm::App(_, args) => args.iter().any(term),
            PTerm::Eps(_, b) => form(b),
        }
    }
    fn form(f: &PForm) -> bool {
        match f {
            PForm::True | PForm::False => false,
            PForm::Eq(..) => true,
            PForm::Atom(_, args) => args.iter().any(term),
            PForm::Not(a) => form(a),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().any(form),
            PForm::Imp(a, b) | PForm::Iff(a, b) => form(a) || form(b),
            PForm::Forall(_, b) | PForm::Exists(_, b) => form(b),
        }
    }
    statements.iter().any(|s| form(&s.form))
}

/// The weights, in the order on terms, of the function symbols that an
/// axiom defines: `f(X1, ..., Xn) = t` (under universal quantifiers), the
/// `Xi` distinct variables, `t` over them without `f`. `f` weighs enough
/// for `f(X1, ..., Xn)` to be above `t`, so that the equation, as a rewrite
/// rule, rewrites `f` away. Nested definitions are followed; a symbol with
/// a recursive definition keeps its weight. Function symbols weigh
/// `base(name, arity)` otherwise (1 by default); only the symbols that
/// weigh more than that are in the result.
pub fn definition_weights(
    statements: &[Statement],
    base: &dyn Fn(&str, u32) -> u32,
) -> FxHashMap<(String, u32), u32> {
    fn has_sym(t: &PTerm, f: &str) -> bool {
        match t {
            PTerm::Var(_) => false,
            PTerm::App(g, args) => g == f || args.iter().any(|a| has_sym(a, f)),
            PTerm::Eps(..) => true,
        }
    }
    fn vars_in(t: &PTerm, vs: &[String]) -> bool {
        match t {
            PTerm::Var(v) => vs.contains(v),
            PTerm::App(_, args) => args.iter().all(|a| vars_in(a, vs)),
            PTerm::Eps(..) => false,
        }
    }
    fn weight(t: &PTerm, w: &FxHashMap<(String, u32), u32>, base: &dyn Fn(&str, u32) -> u32) -> u32 {
        match t {
            PTerm::Var(_) => 1,
            PTerm::App(g, args) => {
                let n = args.len() as u32;
                let own = w.get(&(g.clone(), n)).copied().unwrap_or_else(|| base(g, n));
                args.iter().fold(own, |k, a| k.saturating_add(weight(a, w, base)))
            }
            PTerm::Eps(..) => 1,
        }
    }
    let mut defs: Vec<(String, u32, &PTerm)> = Vec::new();
    let mut recursive: Vec<(String, u32)> = Vec::new();
    for s in statements.iter().filter(|s| s.role == Role::Axiom) {
        let mut f = &s.form;
        while let PForm::Forall(_, b) = f {
            f = b;
        }
        let PForm::Eq(a, b) = f else { continue };
        for (l, r) in [(a, b), (b, a)] {
            let PTerm::App(g, args) = l else { continue };
            let vs: Vec<String> = args
                .iter()
                .filter_map(|a| if let PTerm::Var(v) = a { Some(v.clone()) } else { None })
                .collect();
            let distinct = vs.iter().enumerate().all(|(i, v)| !vs[..i].contains(v));
            if vs.len() != args.len() || !distinct || !vars_in(r, &vs) {
                continue;
            }
            if has_sym(r, g) {
                recursive.push((g.clone(), args.len() as u32));
            } else {
                defs.push((g.clone(), args.len() as u32, r));
            }
        }
    }
    defs.retain(|(g, n, _)| !recursive.contains(&(g.clone(), *n)));
    let mut w = FxHashMap::default();
    for _ in 0..8 {
        let mut changed = false;
        for (g, n, r) in &defs {
            let need = weight(r, &w, base).saturating_sub(*n).saturating_add(1).max(1);
            let e = w.entry((g.clone(), *n)).or_insert_with(|| base(g, *n));
            if need > *e {
                *e = need;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    w.retain(|(g, n), x| *x > base(g, *n));
    w
}

/// Calls `g` on every term of `f`, subterms and the terms inside epsilon
/// terms included.
fn each_term(f: &PForm, g: &mut dyn FnMut(&PTerm)) {
    fn term(t: &PTerm, g: &mut dyn FnMut(&PTerm)) {
        g(t);
        match t {
            PTerm::Var(_) => {}
            PTerm::App(_, args) => args.iter().for_each(|a| term(a, g)),
            PTerm::Eps(_, b) => each_term(b, g),
        }
    }
    match f {
        PForm::True | PForm::False => {}
        PForm::Eq(a, b) => {
            term(a, g);
            term(b, g);
        }
        PForm::Atom(_, args) => args.iter().for_each(|a| term(a, g)),
        PForm::Not(a) => each_term(a, g),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| each_term(x, g)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            each_term(a, g);
            each_term(b, g);
        }
        PForm::Forall(_, b) | PForm::Exists(_, b) => each_term(b, g),
    }
}

/// The equality axioms for the symbols of `statements`, which then read
/// `=` as an ordinary predicate: reflexivity, symmetry, transitivity, and
/// congruence for every function and predicate symbol, one axiom per
/// argument position (narrow clauses are cheaper here than one wide one);
/// for each pair of distinct objects (`"Apple"`, interpreted as themselves
/// in TPTP), their inequality; and, for the epsilon terms of the input, the
/// epsilon-equality formulas (`eps_equality`).
pub fn equality_axioms(statements: &[Statement]) -> Vec<Statement> {
    use std::collections::BTreeMap;
    fn term(t: &PTerm, funs: &mut BTreeMap<String, usize>, preds: &mut BTreeMap<String, usize>) {
        match t {
            PTerm::Var(_) => {}
            PTerm::App(f, args) => {
                if !args.is_empty() {
                    funs.insert(f.clone(), args.len());
                }
                args.iter().for_each(|a| term(a, funs, preds));
            }
            PTerm::Eps(_, b) => form(b, funs, preds),
        }
    }
    fn form(f: &PForm, funs: &mut BTreeMap<String, usize>, preds: &mut BTreeMap<String, usize>) {
        match f {
            PForm::True | PForm::False => {}
            PForm::Eq(a, b) => {
                term(a, funs, preds);
                term(b, funs, preds);
            }
            PForm::Atom(p, args) => {
                if !args.is_empty() {
                    preds.insert(p.clone(), args.len());
                }
                args.iter().for_each(|a| term(a, funs, preds));
            }
            PForm::Not(a) => form(a, funs, preds),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| form(x, funs, preds)),
            PForm::Imp(a, b) | PForm::Iff(a, b) => {
                form(a, funs, preds);
                form(b, funs, preds);
            }
            PForm::Forall(_, b) | PForm::Exists(_, b) => form(b, funs, preds),
        }
    }
    let (mut funs, mut preds) = (BTreeMap::new(), BTreeMap::new());
    for s in statements {
        form(&s.form, &mut funs, &mut preds);
    }
    let v = |x: &str| PTerm::Var(x.to_string());
    let eq = |a: PTerm, b: PTerm| PForm::Eq(a, b);
    let all = |vs: &[String], b: PForm| PForm::Forall(vs.to_vec(), Box::new(b));
    let imp = |a: PForm, b: PForm| PForm::Imp(Box::new(a), Box::new(b));
    let names = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let mut out = vec![
        ("refl", all(&names(&["X"]), eq(v("X"), v("X")))),
        ("sym", all(&names(&["X", "Y"]), imp(eq(v("X"), v("Y")), eq(v("Y"), v("X"))))),
        (
            "trans",
            all(
                &names(&["X", "Y", "Z"]),
                imp(PForm::And(vec![eq(v("X"), v("Y")), eq(v("Y"), v("Z"))]), eq(v("X"), v("Z"))),
            ),
        ),
    ];
    // f(A1..X..An) = f(A1..Y..An), p(A1..X..An) => p(A1..Y..An)
    let position = |n: usize, i: usize, x: &str| -> (Vec<String>, Vec<PTerm>) {
        let mut vs = names(&["X", "Y"]);
        let args = (0..n)
            .map(|k| {
                if k == i {
                    v(x)
                } else {
                    vs.push(format!("A{}", k + 1));
                    v(&format!("A{}", k + 1))
                }
            })
            .collect();
        (vs, args)
    };
    for (f, &n) in &funs {
        for i in 0..n {
            let (vs, a) = position(n, i, "X");
            let (_, b) = position(n, i, "Y");
            let body = imp(eq(v("X"), v("Y")), eq(PTerm::App(f.clone(), a), PTerm::App(f.clone(), b)));
            out.push(("fun", all(&vs, body)));
        }
    }
    for (p, &n) in &preds {
        for i in 0..n {
            let (vs, a) = position(n, i, "X");
            let (_, b) = position(n, i, "Y");
            let body = imp(
                PForm::And(vec![eq(v("X"), v("Y")), PForm::Atom(p.clone(), a)]),
                PForm::Atom(p.clone(), b),
            );
            out.push(("pred", all(&vs, body)));
        }
    }
    // "Apple" != "Microsoft" is implicit in TPTP
    let mut distinct = std::collections::BTreeSet::new();
    for s in statements {
        each_term(&s.form, &mut |t| {
            if let PTerm::App(f, args) = t
                && args.is_empty()
                && f.starts_with('"')
            {
                distinct.insert(f.clone());
            }
        });
    }
    let distinct: Vec<String> = distinct.into_iter().collect();
    for (i, a) in distinct.iter().enumerate() {
        for b in &distinct[i + 1..] {
            let ne = PForm::Not(Box::new(eq(PTerm::App(a.clone(), vec![]), PTerm::App(b.clone(), vec![]))));
            out.push(("distinct", ne));
        }
    }
    for f in eps_equality(statements) {
        out.push(("eps", f));
    }
    let file: Arc<str> = Arc::from(EQUALITY_AXIOMS);
    out.into_iter()
        .enumerate()
        .map(|(k, (kind, form))| Statement {
            name: format!("epic_equality_{}_{}", kind, k),
            role: Role::Axiom,
            form,
            role_name: "axiom".into(),
            cnf: false,
            file: file.clone(),
            thf: None,
            written: None,
        })
        .collect()
}

/// The epsilon-equality formulas for the epsilon terms of `statements`
/// (Miyamoto and Moser, The Epsilon Calculus with Equality and Herbrand
/// Complexity, 2019, Definition 4.4): `u = v => eps x A(x;u) = eps x
/// A(x;v)`, where `eps x A(x;a1..an)` is the term's epsilon matrix: each of
/// its maximal subterms without a variable that the term binds, one per
/// occurrence, becomes a parameter. One formula per parameter, as for a
/// function symbol (their Section 7.3), so that equals can be replaced by
/// equals inside epsilon terms: from `a = b`, `p(@+[X] : q(X,a))` gives
/// `p(@+[X] : q(X,b))`. Translation turns each into congruence for the
/// term's epsilon symbol. First-order input needs none (their Lemma 3.9:
/// critical formulas and the equality axioms prove what predicate logic
/// with equality proves), and has no epsilon terms to give any.
fn eps_equality(statements: &[Statement]) -> Vec<PForm> {
    use std::collections::{BTreeSet, HashSet};
    fn fv_t(t: &PTerm, out: &mut BTreeSet<String>) {
        match t {
            PTerm::Var(v) => {
                out.insert(v.clone());
            }
            PTerm::App(_, args) => args.iter().for_each(|a| fv_t(a, out)),
            PTerm::Eps(y, b) => {
                let mut s = BTreeSet::new();
                fv_f(b, &mut s);
                s.remove(y);
                out.extend(s);
            }
        }
    }
    fn fv_f(f: &PForm, out: &mut BTreeSet<String>) {
        match f {
            PForm::True | PForm::False => {}
            PForm::Eq(a, b) => {
                fv_t(a, out);
                fv_t(b, out);
            }
            PForm::Atom(_, args) => args.iter().for_each(|a| fv_t(a, out)),
            PForm::Not(a) => fv_f(a, out),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| fv_f(x, out)),
            PForm::Imp(a, b) | PForm::Iff(a, b) => {
                fv_f(a, out);
                fv_f(b, out);
            }
            PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
                let mut s = BTreeSet::new();
                fv_f(b, &mut s);
                vs.iter().for_each(|v| {
                    s.remove(v);
                });
                out.extend(s);
            }
        }
    }
    // the matrix: `bound` holds the variables bound inside the epsilon term
    // on the way down; a subterm free of them is a parameter
    fn abs_t(t: &PTerm, bound: &mut Vec<String>, n: &mut usize) -> PTerm {
        let mut fv = BTreeSet::new();
        fv_t(t, &mut fv);
        if !fv.iter().any(|v| bound.contains(v)) {
            *n += 1;
            return PTerm::Var(format!("EpsEq_A{}", n));
        }
        match t {
            PTerm::Var(v) => PTerm::Var(v.clone()),
            PTerm::App(f, args) => PTerm::App(f.clone(), args.iter().map(|a| abs_t(a, bound, n)).collect()),
            PTerm::Eps(y, b) => {
                bound.push(y.clone());
                let b = abs_f(b, bound, n);
                bound.pop();
                PTerm::Eps(y.clone(), Box::new(b))
            }
        }
    }
    fn abs_f(f: &PForm, bound: &mut Vec<String>, n: &mut usize) -> PForm {
        match f {
            PForm::True => PForm::True,
            PForm::False => PForm::False,
            PForm::Eq(a, b) => PForm::Eq(abs_t(a, bound, n), abs_t(b, bound, n)),
            PForm::Atom(p, args) => PForm::Atom(p.clone(), args.iter().map(|a| abs_t(a, bound, n)).collect()),
            PForm::Not(a) => PForm::Not(Box::new(abs_f(a, bound, n))),
            PForm::And(xs) => PForm::And(xs.iter().map(|x| abs_f(x, bound, n)).collect()),
            PForm::Or(xs) => PForm::Or(xs.iter().map(|x| abs_f(x, bound, n)).collect()),
            PForm::Imp(a, b) => PForm::Imp(Box::new(abs_f(a, bound, n)), Box::new(abs_f(b, bound, n))),
            PForm::Iff(a, b) => PForm::Iff(Box::new(abs_f(a, bound, n)), Box::new(abs_f(b, bound, n))),
            PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
                let k = bound.len();
                bound.extend(vs.iter().cloned());
                let b = Box::new(abs_f(b, bound, n));
                bound.truncate(k);
                if matches!(f, PForm::Forall(..)) {
                    PForm::Forall(vs.clone(), b)
                } else {
                    PForm::Exists(vs.clone(), b)
                }
            }
        }
    }
    // a parameter replaced by a term (the parameters are fresh names, which
    // no binder of the matrix captures)
    fn sub_t(t: &PTerm, x: &str, by: &PTerm) -> PTerm {
        match t {
            PTerm::Var(v) if v == x => by.clone(),
            PTerm::Var(v) => PTerm::Var(v.clone()),
            PTerm::App(f, args) => PTerm::App(f.clone(), args.iter().map(|a| sub_t(a, x, by)).collect()),
            PTerm::Eps(y, b) => PTerm::Eps(y.clone(), Box::new(sub_f(b, x, by))),
        }
    }
    fn sub_f(f: &PForm, x: &str, by: &PTerm) -> PForm {
        let s = |g: &PForm| sub_f(g, x, by);
        match f {
            PForm::True => PForm::True,
            PForm::False => PForm::False,
            PForm::Eq(a, b) => PForm::Eq(sub_t(a, x, by), sub_t(b, x, by)),
            PForm::Atom(p, args) => PForm::Atom(p.clone(), args.iter().map(|a| sub_t(a, x, by)).collect()),
            PForm::Not(a) => PForm::Not(Box::new(s(a))),
            PForm::And(xs) => PForm::And(xs.iter().map(s).collect()),
            PForm::Or(xs) => PForm::Or(xs.iter().map(s).collect()),
            PForm::Imp(a, b) => PForm::Imp(Box::new(s(a)), Box::new(s(b))),
            PForm::Iff(a, b) => PForm::Iff(Box::new(s(a)), Box::new(s(b))),
            PForm::Forall(vs, b) => PForm::Forall(vs.clone(), Box::new(s(b))),
            PForm::Exists(vs, b) => PForm::Exists(vs.clone(), Box::new(s(b))),
        }
    }
    // every epsilon term, nested ones included, with its number of parameters
    fn walk_t(t: &PTerm, out: &mut Vec<(PTerm, usize)>) {
        match t {
            PTerm::Var(_) => {}
            PTerm::App(_, args) => args.iter().for_each(|a| walk_t(a, out)),
            PTerm::Eps(y, b) => {
                let mut n = 0;
                let m = abs_f(b, &mut vec![y.clone()], &mut n);
                out.push((PTerm::Eps(y.clone(), Box::new(m)), n));
                walk_f(b, out);
            }
        }
    }
    fn walk_f(f: &PForm, out: &mut Vec<(PTerm, usize)>) {
        match f {
            PForm::True | PForm::False => {}
            PForm::Eq(a, b) => {
                walk_t(a, out);
                walk_t(b, out);
            }
            PForm::Atom(_, args) => args.iter().for_each(|a| walk_t(a, out)),
            PForm::Not(a) => walk_f(a, out),
            PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| walk_f(x, out)),
            PForm::Imp(a, b) | PForm::Iff(a, b) => {
                walk_f(a, out);
                walk_f(b, out);
            }
            PForm::Forall(_, b) | PForm::Exists(_, b) => walk_f(b, out),
        }
    }
    let mut terms = Vec::new();
    for s in statements {
        walk_f(&s.form, &mut terms);
    }
    let v = |x: &str| PTerm::Var(x.to_string());
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for (m, n) in terms {
        if n == 0 || !seen.insert(show_formula(&PForm::Eq(m.clone(), m.clone()))) {
            continue;
        }
        let PTerm::Eps(y, body) = &m else { continue };
        for i in 1..=n {
            let a = format!("EpsEq_A{}", i);
            let at = |by: &str| PTerm::Eps(y.clone(), Box::new(sub_f(body, &a, &v(by))));
            let mut vs = vec!["EpsEq_X".to_string(), "EpsEq_Y".to_string()];
            vs.extend((1..=n).filter(|&j| j != i).map(|j| format!("EpsEq_A{}", j)));
            let body = PForm::Imp(
                Box::new(PForm::Eq(v("EpsEq_X"), v("EpsEq_Y"))),
                Box::new(PForm::Eq(at("EpsEq_X"), at("EpsEq_Y"))),
            );
            out.push(PForm::Forall(vs, Box::new(body)));
        }
    }
    out
}
