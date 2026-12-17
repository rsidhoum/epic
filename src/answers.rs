//! Answers to an existential conjecture or a question: the values of its
//! variables, read off the critical formulas of a checked proof, and
//! checked again.
//!
//! The conjecture `? [X1..Xk] : B` is translated with universal force:
//! `e1 = eps X1. B'(X1, e2(X1), ..)`, `e2(X1) = eps X2. B'(X1, X2, ..)`,
//! and so on, and its input is `~B'(e1, e2(e1), ..)`. A refutation must
//! instantiate them: with critical formulas of `e1` at some witnesses
//! `t`, of `e2(t)` at some `u`, ... The candidate tuples are the paths
//! `t, u, ..` through the pairs of the proof. A tuple that has an epsilon
//! term of these types is left out, since it would say "the x such that
//! B"; unless an axiom that the proof uses has the same type, whose
//! epsilon terms then name its witnesses: such a term is also its own
//! candidate.
//!
//! The answer rests on a check alone: the inputs that the proof uses but
//! the conjecture's (axioms only), its critical formulas and its equality
//! lemmas, together with `~B'(T)` for each tuple `T`, are refuted by
//! reverse unit propagation. Critical formulas are valid, and the lemmas
//! are valid in logic with equality, so the axioms imply
//! `B'(T1) | .. | B'(Tm)`, which is `B(T1) | .. | B(Tm)` under any choice
//! function: the disjunctive answer. The extraction of the candidates can
//! only miss answers. Then each tuple that the refutation does not need
//! is left out. If the axioms refute without any tuple, they imply every
//! answer, and none is given.
//!
//! A search may have named closed terms by epsilon terms `eps x. x = t`
//! (`Store::closed_name`), which then stand in its witnesses. Such a name
//! is `t` under every choice function, so the answer has `t` in its place.

use crate::check;
use crate::cnf::Encoder;
use crate::problem::Problem;
use crate::proof;
use crate::refutation::{CHECK_CONFLICTS, Proof, Refutation};
use crate::store::{Store, SymKind, TermId, TermNode};
use crate::tptp::{PForm, Role, free_vars};
use crate::translate;
use rustc_hash::{FxHashMap, FxHashSet};

/// The most candidate tuples.
const MAX_TUPLES: usize = 64;

/// The most tuples that are tried without.
const SHRINK: usize = 16;

/// The longest tuple printed, in characters: beyond, no answer.
const MAX_TEXT: usize = 200;

/// The tuples of a checked answer to the conjecture of the problem, or
/// why there is none. A constant that no statement has (as
/// the `bot` of a problem without constants) is replaced by a variable:
/// the answer holds for any value there.
pub fn find(r: &mut Refutation, problem: &Problem, proof: &Proof) -> Result<Vec<Vec<TermId>>, &'static str> {
    let mut conjectures = problem.statements.iter().filter(|s| s.role == Role::Conjecture);
    let (Some(s), None) = (conjectures.next(), conjectures.next()) else {
        return Err("not one conjecture");
    };
    let mut free = Vec::new();
    free_vars(&s.form, &mut Vec::new(), &mut free);
    if s.cnf || !free.is_empty() || !matches!(s.form, PForm::Exists(..)) {
        return Err("the conjecture is not existential");
    }
    if problem.sorts.is_some() || r.st.per_occurrence {
        return Err("a higher-order problem, or one with epsilon terms");
    }
    let conjecture = r.inputs.iter().position(|i| i.role == Role::Conjecture).ok_or("no conjecture input")?;
    if !proof.inputs.contains(&conjecture) {
        return Err("the proof does not use the conjecture");
    }
    if proof.inputs.iter().any(|&i| r.inputs[i].role == Role::NegatedConjecture) {
        return Err("the proof uses a negated conjecture");
    }
    if proof.checked.is_none() {
        return Err("the proof is not checked");
    }
    let st = &mut *r.st;
    let (own, open) = translate::open_exists(st, s, None).map_err(|_| "the conjecture is not translated")?;
    let closed = close(st, open, &own);
    if r.inputs[conjecture].form != st.f_not(closed) {
        return Err("the conjecture is translated otherwise (a bug)");
    }
    let tuples = candidates(st, r.inputs.as_slice(), proof, conjecture, &own);
    // the clauses of the proof but the conjecture's, and each tuple's
    // negation under a guard
    let mut enc = Encoder::new();
    for &i in proof.inputs.iter().filter(|&&i| i != conjecture) {
        enc.assert(st, r.inputs[i].form, true, None);
    }
    for &(e, t, _) in &proof.core {
        let f = st.critical(e, t);
        enc.assert(st, f, true, None);
    }
    for (_, f) in &proof.lemmas {
        enc.assert(st, *f, true, None);
    }
    let guards: Vec<i32> = tuples
        .iter()
        .map(|tuple| {
            let g = enc.new_var();
            let f = substitute(st, open, &own, tuple);
            enc.assert(st, f, false, Some(g));
            g
        })
        .collect();
    let base = std::mem::take(&mut enc.out);
    let config = r.config;
    let refuted = |on: &[bool]| {
        let mut clauses = base.clone();
        clauses.extend(guards.iter().zip(on).filter(|g| *g.1).map(|g| vec![*g.0]));
        check::refute(&clauses, CHECK_CONFLICTS, &|| config.expired()).is_some()
    };
    // a proof without witnesses may still show that the axioms are
    // contradictory, whichever search found it
    if tuples.is_empty() {
        return Err(if refuted(&[]) {
            "the axioms alone are contradictory"
        } else {
            "no witness in the proof"
        });
    }
    let mut on = vec![true; tuples.len()];
    if !refuted(&on) {
        return Err("the witnesses do not refute");
    }
    // axioms that refute without any tuple imply every answer: none says
    // anything
    if refuted(&vec![false; tuples.len()]) {
        return Err("the axioms alone are contradictory");
    }
    for i in 0..tuples.len().min(SHRINK) {
        on[i] = false;
        if !refuted(&on) {
            on[i] = true;
        }
    }
    let tuples: Vec<Vec<TermId>> = tuples.into_iter().zip(on).filter(|t| t.1).map(|t| t.0).collect();
    if tuples.is_empty() {
        return Err("the axioms alone are contradictory");
    }
    let mut tuples: Vec<Vec<TermId>> =
        tuples.into_iter().map(|tuple| tuple.into_iter().map(|t| unnamed(st, t)).collect()).collect();
    tuples.sort_unstable();
    tuples.dedup();
    Ok(generalize(st, problem, tuples))
}

/// The candidate tuples: the paths through the witnesses of the proof
/// (see the head of the module).
fn candidates(
    st: &mut Store,
    inputs: &[translate::Input],
    proof: &Proof,
    conjecture: usize,
    own: &[(u32, TermId)],
) -> Vec<Vec<TermId>> {
    let mut witnesses: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
    for &(e, t, _) in &proof.core {
        let w = witnesses.entry(e).or_default();
        if !w.contains(&t) {
            w.push(t);
        }
    }
    let prefix: Vec<u32> = own.iter().filter_map(|&(_, e)| st.eps_type(e)).collect();
    let others = proof.inputs.iter().filter(|&&i| i != conjecture);
    let shared: FxHashSet<u32> = others.flat_map(|&i| inputs[i].choice.iter().copied()).collect();
    let mut tuples: Vec<Vec<TermId>> = vec![Vec::new()];
    for (j, &(_, e)) in own.iter().enumerate() {
        let mut next = Vec::new();
        for tuple in &tuples {
            let e = instance(st, e, &own[..j], tuple);
            let with = |w: TermId| tuple.iter().copied().chain([w]).collect::<Vec<_>>();
            next.extend(witnesses.get(&e).into_iter().flatten().map(|&w| with(w)));
            if st.eps_type(e).is_some_and(|k| shared.contains(&k)) {
                next.push(with(e));
            }
        }
        next.truncate(MAX_TUPLES);
        tuples = next;
    }
    let own_type = |k: u32| prefix.contains(&k) && !shared.contains(&k);
    tuples.retain(|tuple| tuple.iter().all(|&t| !has_type(st, t, &own_type)));
    tuples.sort_unstable();
    tuples.dedup();
    tuples
}

/// The epsilon term `e` (of a variable of the prefix, the outer ones
/// free) where the outer variables are `values`.
fn instance(st: &mut Store, e: TermId, outer: &[(u32, TermId)], values: &[TermId]) -> TermId {
    let env = |v: u32| outer.iter().position(|o| o.0 == v).map(|i| values[i]);
    st.subst_term(e, &env, &mut FxHashMap::default())
}

/// The open body where the variables of the prefix are `values`.
fn substitute(
    st: &mut Store,
    open: crate::store::FId,
    own: &[(u32, TermId)],
    values: &[TermId],
) -> crate::store::FId {
    let env = |v: u32| own.iter().position(|o| o.0 == v).map(|i| values[i]);
    st.subst_form(open, &env, &mut FxHashMap::default(), &mut FxHashMap::default())
}

/// The open body where the variables of the prefix are their epsilon
/// terms, from the inside out: the formula that the conjecture denies.
fn close(st: &mut Store, open: crate::store::FId, own: &[(u32, TermId)]) -> crate::store::FId {
    let mut values = Vec::new();
    for (j, &(_, e)) in own.iter().enumerate() {
        let e = instance(st, e, &own[..j], &values);
        values.push(e);
    }
    substitute(st, open, own, &values)
}

/// Does `t` have a subterm whose epsilon type is one that `bad` says? A
/// name counts as the term it names.
fn has_type(st: &Store, t: TermId, bad: &dyn Fn(u32) -> bool) -> bool {
    st.eps_type(t).is_some_and(bad)
        || st.named(t).is_some_and(|s| has_type(st, s, bad))
        || st.args(t).iter().any(|&a| has_type(st, a, bad))
}

/// `t` where each name (`Store::closed_name`) is the term it names.
fn unnamed(st: &mut Store, t: TermId) -> TermId {
    if let Some(s) = st.named(t) {
        return unnamed(st, s);
    }
    let TermNode::App(f, args) = st.terms[t as usize].node.clone() else { return t };
    let new: Vec<TermId> = args.iter().map(|&a| unnamed(st, a)).collect();
    if new[..] == args[..] { t } else { st.app(f, new) }
}

/// The tuples where each constant that no statement has is a variable
/// `X1`, `X2`, ...
fn generalize(st: &mut Store, problem: &Problem, tuples: Vec<Vec<TermId>>) -> Vec<Vec<TermId>> {
    let mut symbols = Vec::new();
    for s in &problem.statements {
        proof::statement_symbols(&s.form, &mut symbols);
    }
    let foreign: FxHashSet<u32> = (0..st.syms.len() as u32)
        .filter(|&f| {
            let s = &st.syms[f as usize];
            s.kind == SymKind::Func && s.arity == 0 && !symbols.contains(&(s.name.clone(), 0, false))
        })
        .collect();
    let mut vars: Vec<u32> = Vec::new();
    tuples
        .into_iter()
        .map(|tuple| tuple.into_iter().map(|t| replace(st, t, &foreign, &mut vars)).collect())
        .collect()
}

/// `t` where the constants of `foreign` are variables, numbered from 1 in
/// `vars`.
fn replace(st: &mut Store, t: TermId, foreign: &FxHashSet<u32>, vars: &mut Vec<u32>) -> TermId {
    let TermNode::App(f, args) = st.terms[t as usize].node.clone() else { return t };
    if args.is_empty() && foreign.contains(&f) {
        let k = vars.iter().position(|&g| g == f).unwrap_or_else(|| {
            vars.push(f);
            vars.len() - 1
        });
        return st.var(k as u32 + 1);
    }
    let args = args.iter().map(|&a| replace(st, a, foreign, vars)).collect();
    st.app(f, args)
}

/// Prints the answer of the tuples, in the order of their text, and what
/// the epsilon symbols in them stand for; nothing if there is no tuple
/// (the answer would be empty) or if a tuple is too long.
pub fn print(st: &Store, name: &str, tuples: &[Vec<TermId>]) -> Result<(), &'static str> {
    if tuples.is_empty() {
        return Err("no tuple to print");
    }
    let all: Vec<TermId> = tuples.iter().flatten().copied().collect();
    let (shown, lines) = proof::show_terms(st, &all);
    let mut shown = shown.into_iter();
    let mut texts: Vec<String> = tuples
        .iter()
        .map(|tuple| format!("[{}]", shown.by_ref().take(tuple.len()).collect::<Vec<_>>().join(",")))
        .collect();
    if texts.iter().any(|t| t.len() > MAX_TEXT) {
        return Err("a tuple is too long to print");
    }
    texts.sort();
    let answer = if texts.len() == 1 { texts[0].clone() } else { format!("({})", texts.join("|")) };
    println!("% SZS answers Tuple [{answer}|_] for {name}");
    for line in lines {
        println!("{line}");
    }
    Ok(())
}
