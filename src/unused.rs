//! Unused definitions (setting `updr`, after Vampire's
//! `unused_predicate_definition_removal`): an axiom
//! `! [X1,..,Xn] : (p(X1,..,Xn) <=> F)`, where the Xi are distinct and the
//! free variables of F are among them, or `! [X..] : (p(..) => F)`, whose
//! predicate `p` occurs nowhere else in the problem, is left out. Removing
//! one may leave another predicate with its definition alone: the removal
//! goes on until there is none.
//!
//! A search that uses fewer inputs claims nothing more: a refutation of
//! some of the inputs refutes them all. Nor does it miss a proof: a model
//! of the other inputs becomes one of the definition when `p` is read as
//! F (or as false for `=>`), as nothing else says anything of `p`.

use crate::hol::{DEFINITIONS, EXTENSIONALITY, TEMPLATES};
use crate::raw::EPSILON_TYPES;
use crate::tptp::{EQUALITY_AXIOMS, PForm, PTerm, Role, Statement, free_vars};
use rustc_hash::FxHashMap;

/// A predicate: name and arity.
type Key<'a> = (&'a str, usize);

/// Per statement, is it the definition of a predicate that nothing else
/// uses? The equality axioms do not count as uses: they hold whatever the
/// predicate is.
pub fn definitions(statements: &[Statement]) -> Vec<bool> {
    let atoms: Vec<Vec<Key>> = statements
        .iter()
        .map(|s| {
            let mut atoms = Vec::new();
            if &*s.file != EQUALITY_AXIOMS {
                form(&s.form, &mut atoms);
            }
            atoms
        })
        .collect();
    let mut count: FxHashMap<Key, usize> = FxHashMap::default();
    for &p in atoms.iter().flatten() {
        *count.entry(p).or_default() += 1;
    }
    let head: Vec<Option<Key>> = statements.iter().map(definition).collect();
    let mut defining: FxHashMap<Key, Vec<usize>> = FxHashMap::default();
    for (k, p) in head.iter().enumerate() {
        if let Some(p) = p {
            defining.entry(*p).or_default().push(k);
        }
    }
    // a definition whose head is the only occurrence of its predicate
    let alone = |p: Key, count: &FxHashMap<Key, usize>| count.get(&p) == Some(&1);
    let mut todo: Vec<usize> =
        (0..statements.len()).filter(|&k| head[k].is_some_and(|p| alone(p, &count))).collect();
    let mut unused = vec![false; statements.len()];
    while let Some(k) = todo.pop() {
        if unused[k] || !head[k].is_some_and(|p| alone(p, &count)) {
            continue;
        }
        unused[k] = true;
        for &q in &atoms[k] {
            let c = count.get_mut(&q).expect("counted");
            *c -= 1;
            if *c == 1 {
                todo.extend(defining.get(&q).into_iter().flatten());
            }
        }
    }
    unused
}

/// The predicate that a statement defines, if it has the shape of a
/// definition (see above); whether it is used elsewhere is not checked.
fn definition(s: &Statement) -> Option<Key<'_>> {
    let own = [EQUALITY_AXIOMS, DEFINITIONS, EXTENSIONALITY, TEMPLATES, EPSILON_TYPES].contains(&&*s.file);
    if own || s.role != Role::Axiom {
        return None;
    }
    let mut f = &s.form;
    while let PForm::Forall(_, body) = f {
        f = body;
    }
    match f {
        PForm::Imp(a, _) => head(a).map(|(p, args)| (p, args.len())),
        PForm::Iff(a, b) => defines(a, b).or_else(|| defines(b, a)),
        _ => None,
    }
}

/// The predicate and the arguments of an atom.
fn head(a: &PForm) -> Option<(&str, &[PTerm])> {
    match a {
        PForm::Atom(p, args) => Some((p, args)),
        _ => None,
    }
}

/// The predicate of `a`, if `a <=> f` defines it: its arguments are
/// distinct variables, and `f` says nothing of other variables.
fn defines<'a>(a: &'a PForm, f: &PForm) -> Option<Key<'a>> {
    let (p, args) = head(a)?;
    let mut vars: Vec<&str> = Vec::new();
    for t in args {
        match t {
            PTerm::Var(x) if !vars.contains(&x.as_str()) => vars.push(x),
            _ => return None,
        }
    }
    let mut free = Vec::new();
    free_vars(f, &mut Vec::new(), &mut free);
    free.iter().all(|x| vars.contains(&x.as_str())).then_some((p, args.len()))
}

fn term<'a>(t: &'a PTerm, out: &mut Vec<Key<'a>>) {
    match t {
        PTerm::Var(_) => {}
        PTerm::App(_, args) => args.iter().for_each(|a| term(a, out)),
        PTerm::Eps(_, body) => form(body, out),
    }
}

/// The predicates of the atoms of `f`, once per occurrence.
fn form<'a>(f: &'a PForm, out: &mut Vec<Key<'a>>) {
    match f {
        PForm::True | PForm::False => {}
        PForm::Atom(p, args) => {
            out.push((p, args.len()));
            args.iter().for_each(|a| term(a, out));
        }
        PForm::Eq(a, b) => {
            term(a, out);
            term(b, out);
        }
        PForm::Not(a) | PForm::Forall(_, a) | PForm::Exists(_, a) => form(a, out),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| form(x, out)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            form(a, out);
            form(b, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    /// `p(X, Y)`.
    fn atom(p: &str, vars: &[&str]) -> PForm {
        PForm::Atom(p.into(), vars.iter().map(|v| PTerm::Var(v.to_string())).collect())
    }

    fn axiom(form: PForm) -> Statement {
        let (role_name, file) = ("axiom".into(), Arc::from("p"));
        Statement {
            name: String::new(),
            role: Role::Axiom,
            form,
            role_name,
            cnf: false,
            file,
            thf: None,
            written: None,
        }
    }

    fn all(vars: &[&str], f: PForm) -> PForm {
        PForm::Forall(vars.iter().map(|v| v.to_string()).collect(), Box::new(f))
    }

    #[test]
    fn definitions_go_one_after_the_other() {
        let iff = |a, b| PForm::Iff(Box::new(a), Box::new(b));
        let imp = |a, b| PForm::Imp(Box::new(a), Box::new(b));
        let statements = [
            // p is used nowhere else: out; then q is alone: out
            axiom(all(&["X"], iff(atom("p", &["X"]), atom("q", &["X"])))),
            axiom(all(&["X"], imp(atom("q", &["X"]), atom("r", &["X"])))),
            // r is used below
            axiom(all(&["X"], iff(atom("r", &["X"]), atom("s", &["X"])))),
            axiom(atom("r", &["Y"])),
            // Y is not an argument of t: no definition
            axiom(all(&["X", "Y"], iff(atom("t", &["X"]), atom("r", &["Y"])))),
            // the same variable twice: no definition
            axiom(all(&["X"], iff(atom("u", &["X", "X"]), atom("r", &["X"])))),
            // the other side is a definition of w/2, whatever Y is
            axiom(all(&["X", "Y"], iff(atom("w", &["X", "Y"]), atom("r", &["X"])))),
            // v occurs on both sides
            axiom(all(&["X"], iff(atom("v", &["X"]), atom("v", &["X"])))),
        ];
        assert_eq!(definitions(&statements), [true, true, false, false, false, false, true, false]);
        let mut conjecture = statements.clone();
        conjecture[0].role = Role::Conjecture;
        assert_eq!(definitions(&conjecture)[..2], [false; 2]);
    }
}
