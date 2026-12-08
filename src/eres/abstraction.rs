//! Lambda terms made in the search, in higher-order problems (`pattern`).
//!
//! Where a variable applied to arguments, `F @ s`, meets a term `t` (a
//! literal of the other sign, or the other side of an inequation),
//! first-order unification has no answer, and higher-order unification has
//! `F := ^ [X] : t'`, with `X` for subterms of `t` that are to be `s`. Those
//! lambda terms are made here, up to a limit: `t'` is `t` with `X` for all
//! occurrences of one subterm, and its other subterms without `X` become
//! parameters, so that `t'` says no more than where `X` goes. The lambda
//! term then gets a definition like those of the problem (`beta`), by which
//! resolution and superposition bind `F` to it.

use super::*;
use crate::hol::{Head, Lambda, Sorts, TEMPLATES, Ty};
use crate::store::TermNode;
use crate::tptp::{PForm, PTerm, Role, Statement};
use crate::translate;

/// The most lambda terms, and the heaviest body.
const MAX_LAMBDAS: usize = 40;
const MAX_WEIGHT: u32 = 24;

/// The subterms that one variable may replace, and the choices for all.
const MAX_SUBTERMS: usize = 4;
const MAX_CHOICES: usize = 8;

/// The most literals kept to make lambda terms of.
const MAX_LITERALS: usize = 200;

/// What a lambda term is made of.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Body {
    Atom(AtomId),
    Term(TermId),
}

/// How a variable is applied.
struct Function {
    /// The functions that apply it, the innermost first; is the value a
    /// formula?
    aps: Vec<SymId>,
    formula: bool,
    /// The types of the arguments, of the variable, and of the value.
    args: Vec<Ty>,
    ty: Ty,
    value: Ty,
    /// As a formula, the signs of the literals.
    signs: [bool; 2],
}

pub(super) struct Abstraction {
    sorts: Sorts,
    functions: Vec<Function>,
    literals: Vec<Lit>,
    made: FxHashSet<(Vec<SymId>, Body)>,
    pub lambdas: Vec<Lambda>,
}

impl Abstraction {
    pub fn new(sorts: &Sorts) -> Self {
        Abstraction {
            sorts: sorts.clone(),
            functions: Vec::new(),
            literals: Vec::new(),
            made: FxHashSet::default(),
            lambdas: Vec::new(),
        }
    }

    fn fun(&self, st: &Store, f: SymId) -> Option<&(Vec<Ty>, Ty)> {
        let s = &st.syms[f as usize];
        self.sorts.funs.get(&(s.name.clone(), s.arity as usize))
    }

    fn type_of(&self, st: &Store, t: TermId) -> Option<Ty> {
        match &st.terms[t as usize].node {
            TermNode::Var(_) => None,
            TermNode::App(f, _) => self.fun(st, *f).map(|x| x.1),
        }
    }

    /// The types of the arguments of an atom.
    fn arg_types(&self, st: &Store, a: AtomId) -> Vec<Option<Ty>> {
        let info = &st.atoms[a as usize];
        let s = &st.syms[info.pred as usize];
        if s.name == "=" {
            let ty = info.args.iter().find_map(|&t| self.type_of(st, t));
            return vec![ty; 2];
        }
        match self.sorts.preds.get(&(s.name.clone(), s.arity as usize)) {
            Some(tys) => tys.iter().map(|&t| Some(t)).collect(),
            None => vec![None; info.args.len()],
        }
    }

    /// The subterms of `t`, of type `ty`, with their types.
    fn subterms(&self, st: &Store, t: TermId, ty: Option<Ty>, out: &mut Vec<(TermId, Ty)>) {
        if let Some(ty) = ty
            && !out.contains(&(t, ty))
        {
            out.push((t, ty));
        }
        if let TermNode::App(f, args) = &st.terms[t as usize].node
            && let Some((tys, _)) = self.fun(st, *f)
        {
            for (&x, &ty) in args.iter().zip(tys) {
                self.subterms(st, x, Some(ty), out);
            }
        }
    }

    /// The choices of what the variables of `f` replace in `body`.
    fn choices(&self, st: &Store, f: &Function, body: Body) -> Vec<Vec<Option<TermId>>> {
        let mut subterms = Vec::new();
        match body {
            Body::Atom(a) => {
                for (&t, ty) in st.atoms[a as usize].args.iter().zip(self.arg_types(st, a)) {
                    self.subterms(st, t, ty, &mut subterms);
                }
            }
            Body::Term(t) => {
                self.subterms(st, t, None, &mut subterms);
            }
        }
        let mut choices: Vec<Vec<Option<TermId>>> = vec![Vec::new()];
        for &a in &f.args {
            let mine: Vec<Option<TermId>> = subterms
                .iter()
                .filter(|x| x.1 == a)
                .map(|x| Some(x.0))
                .take(MAX_SUBTERMS)
                .chain((f.args.len() > 1).then_some(None))
                .collect();
            let mut next = Vec::new();
            for c in &choices {
                for &x in mine.iter().filter(|x| x.is_none() || !c.contains(x)) {
                    next.push(c.iter().copied().chain([x]).collect());
                }
            }
            choices = next;
        }
        choices.retain(|c: &Vec<Option<TermId>>| c.iter().any(Option::is_some));
        choices.truncate(MAX_CHOICES);
        choices
    }
}

/// A body being made: the terms that the variables `0..n` replace, and the
/// types of its parameters, the variables from `n` on.
struct Skeleton<'a> {
    of: &'a Abstraction,
    vars: &'a [Option<TermId>],
    params: Vec<Ty>,
}

impl Skeleton<'_> {
    /// `t`, of type `ty`, and whether it has one of the variables.
    fn term(&mut self, st: &mut Store, t: TermId, ty: Option<Ty>) -> Option<(TermId, bool)> {
        if let Some(i) = self.vars.iter().position(|&x| x == Some(t)) {
            return Some((st.var(i as u32), true));
        }
        let before = self.params.len();
        if let TermNode::App(f, args) = st.terms[t as usize].node.clone() {
            let tys: Vec<Option<Ty>> = match self.of.fun(st, f) {
                Some((tys, _)) => tys.iter().map(|&t| Some(t)).collect(),
                None => Vec::new(),
            };
            if tys.len() == args.len() && !args.is_empty() {
                let mut new = Vec::new();
                let mut has = false;
                for (&x, ty) in args.iter().zip(tys) {
                    let (x, h) = self.term(st, x, ty)?;
                    new.push(x);
                    has |= h;
                }
                if has {
                    return Some((st.app(f, new), true));
                }
            } else if self.vars.iter().flatten().any(|&x| st.has_subterm(t, x)) {
                return None; // inside an epsilon term
            }
        }
        self.params.truncate(before);
        self.params.push(ty?);
        Some((st.var((self.vars.len() + before) as u32), false))
    }

    fn body(&mut self, st: &mut Store, body: Body) -> Option<Body> {
        match body {
            Body::Atom(a) => {
                let info = st.atoms[a as usize].clone();
                let tys = self.of.arg_types(st, a);
                let mut new = Vec::new();
                for (&t, ty) in info.args.iter().zip(tys) {
                    new.push(self.term(st, t, ty)?.0);
                }
                Some(Body::Atom(st.atom(info.pred, new)))
            }
            Body::Term(t) => {
                let ty = self.of.type_of(st, t);
                Some(Body::Term(self.term(st, t, ty)?.0))
            }
        }
    }
}

fn show_term(st: &Store, t: TermId, names: &[String]) -> PTerm {
    match &st.terms[t as usize].node {
        TermNode::Var(v) => PTerm::Var(names[*v as usize].clone()),
        TermNode::App(f, args) => {
            let args = args.iter().map(|&x| show_term(st, x, names)).collect();
            PTerm::App(st.syms[*f as usize].name.clone(), args)
        }
    }
}

fn show_atom(st: &Store, a: AtomId, names: &[String]) -> PForm {
    let info = &st.atoms[a as usize];
    let name = st.syms[info.pred as usize].name.clone();
    let mut args: Vec<PTerm> = info.args.iter().map(|&t| show_term(st, t, names)).collect();
    if name == "=" && args.len() == 2 {
        let r = args.pop().unwrap();
        return PForm::Eq(args.pop().unwrap(), r);
    }
    PForm::Atom(name, args)
}

impl Eres {
    /// Make the lambda terms that clause `g`, now given, calls for; it
    /// infers on its literals `elig`.
    pub(super) fn abstract_given(&mut self, st: &mut Store, g: u32, elig: &[usize]) {
        if self.abstraction.is_none() || self.clauses[g as usize].definition {
            return;
        }
        let lits = self.clauses[g as usize].lits.clone();
        for (i, &(a, s)) in lits.iter().enumerate() {
            if self.flexible(st, a) {
                let t = st.atoms[a as usize].args[0];
                let Some((k, new)) = self.function(st, t, true, s) else { continue };
                if new {
                    let others = self.abstraction.as_ref().map(|x| x.literals.clone()).unwrap_or_default();
                    for &(b, _) in others.iter().filter(|l| l.1 != s) {
                        self.abstractions(st, k, Body::Atom(b));
                    }
                }
            } else if let (Some([l, r]), false) = (self.sides(st, a), s) {
                for (x, t) in [(l, r), (r, l)] {
                    if let Some((k, _)) = self.function(st, x, false, false) {
                        self.abstractions(st, k, Body::Term(t));
                    }
                }
            } else if elig.contains(&i) {
                let Some(x) = &mut self.abstraction else { return };
                if x.literals.len() < MAX_LITERALS && !x.literals.contains(&(a, s)) {
                    x.literals.push((a, s));
                    let functions: Vec<usize> = (0..x.functions.len())
                        .filter(|&k| x.functions[k].formula && x.functions[k].signs[!s as usize])
                        .collect();
                    for k in functions {
                        self.abstractions(st, k, Body::Atom(a));
                    }
                }
            }
        }
    }

    /// How the variable that heads `t` is applied, in a literal of sign
    /// `s`, and whether that is new; `None` if `t` is no variable applied to
    /// arguments.
    fn function(&mut self, st: &Store, t: TermId, formula: bool, s: bool) -> Option<(usize, bool)> {
        let heads = &self.beta.as_ref()?.heads;
        let aps = heads.variable_applied(st, t)?;
        let x = self.abstraction.as_mut()?;
        if let Some(k) = x.functions.iter().position(|f| f.aps == aps && f.formula == formula) {
            let seen = &mut x.functions[k].signs[s as usize];
            return Some((k, !std::mem::replace(seen, true)));
        }
        let mut args = Vec::new();
        for &f in &aps {
            args.push(*x.fun(st, f)?.0.get(1)?);
        }
        let ty = *x.fun(st, aps[0])?.0.first()?;
        let value = x.fun(st, *aps.last()?)?.1;
        let mut signs = [false; 2];
        signs[s as usize] = true;
        x.functions.push(Function { aps, formula, args, ty, value, signs });
        Some((x.functions.len() - 1, true))
    }

    /// The lambda terms for function `k` made of `body`.
    fn abstractions(&mut self, st: &mut Store, k: usize, body: Body) {
        let Some(x) = &self.abstraction else { return };
        let f = &x.functions[k];
        let weight = match body {
            Body::Atom(a) => lit_weight(st, a),
            Body::Term(t) => st.terms[t as usize].weight,
        };
        if weight > MAX_WEIGHT || x.lambdas.len() >= MAX_LAMBDAS {
            return;
        }
        if let Body::Term(t) = body
            && x.type_of(st, t) != Some(f.value)
        {
            return;
        }
        for choice in x.choices(st, f, body) {
            self.abstract_body(st, k, body, &choice);
        }
    }

    fn abstract_body(&mut self, st: &mut Store, k: usize, body: Body, vars: &[Option<TermId>]) -> Option<()> {
        let x = self.abstraction.as_ref()?;
        let mut skeleton = Skeleton { of: x, vars, params: Vec::new() };
        let body = skeleton.body(st, body)?;
        let params = skeleton.params;
        // a parameter applied to arguments says nothing
        let heads = &self.beta.as_ref()?.heads;
        let nothing = match body {
            Body::Atom(a) => heads.flexible(st, a),
            Body::Term(t) => heads.term(st, t).is_none(),
        };
        let x = self.abstraction.as_mut()?;
        let aps = x.functions[k].aps.clone();
        if nothing || x.lambdas.len() >= MAX_LAMBDAS || !x.made.insert((aps.clone(), body)) {
            return None;
        }
        // the definition
        let mut number = x.lambdas.len();
        while st.syms.iter().any(|s| s.name == format!("lambda{number}")) {
            number += 1;
        }
        let name = format!("lambda{number}");
        let f = &x.functions[k];
        let tys: Vec<Ty> = f.args.iter().chain(&params).copied().collect();
        let names: Vec<String> = (0..tys.len()).map(|i| format!("L{number}_{i}")).collect();
        let n = f.args.len();
        let var = |i: usize| PTerm::Var(names[i].clone());
        let mut lhs = PTerm::App(name.clone(), (n..tys.len()).map(var).collect());
        for (i, &ap) in aps.iter().enumerate() {
            lhs = PTerm::App(st.syms[ap as usize].name.clone(), vec![lhs, var(i)]);
        }
        let form = match body {
            Body::Atom(a) => PForm::Iff(
                Box::new(PForm::Atom(x.sorts.holds.clone(), vec![lhs])),
                Box::new(show_atom(st, a, &names)),
            ),
            Body::Term(t) => PForm::Eq(lhs, show_term(st, t, &names)),
        };
        let all = names[n..].iter().chain(&names[..n]).cloned().collect();
        let lambda = Lambda {
            symbol: (name.clone(), params.len()),
            sort: (params.clone(), f.ty),
            vars: names.iter().cloned().zip(tys).collect(),
            definition: Statement {
                name: format!("{name}_def"),
                role: Role::Axiom,
                form: PForm::Forall(all, Box::new(form)),
                role_name: "axiom".into(),
                cnf: false,
                file: TEMPLATES.into(),
                thf: None,
            },
        };
        lambda.declare(&mut x.sorts);
        let (own, open) = translate::open(st, &lambda.definition, Some(&x.sorts)).ok()?;
        x.lambdas.push(lambda);
        let map: FxHashMap<u32, TermId> =
            own.iter().enumerate().map(|(i, &(v, _))| (v, st.var(i as u32))).collect();
        let env = |v: u32| map.get(&v).copied();
        let form = st.subst_form(open, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
        let input = self.gvars.len() as u32;
        self.gvars.push(own);
        let head = Head { symbol: name, arity: params.len(), applied: n as u32 };
        for c in distribute(st, form, true, MAX_CLAUSES)? {
            let id = self.input_clause(st, input, c)?;
            self.define(st, id, &head);
            // it waits for its turn like a derived clause
            self.inputs_left.pop_back();
            let x = &self.clauses[id as usize];
            let w = Reverse((x.weight + GUESS_COST, id));
            if x.lits.iter().all(|l| !l.1) {
                self.neg.push(w);
            } else {
                self.other.push(w);
            }
            self.fifo.push_back(id);
        }
        self.stats.lambdas += 1;
        Some(())
    }
}
