//! Rewriting of the input formulas before the search, by settings common to
//! every search: `simp` drops `$true` and `$false` and merges nested
//! connectives, outside the operands of `<=>` (`simplify`), `ms` moves
//! quantifiers inward (`miniscope`), `defimp` keeps one direction of a
//! definition used in one polarity (`one_way`).
//!
//! A strategy with such a setting rewrites each statement F into a formula
//! M, in its own store. The search reads the translation of M in place of
//! that of F (`Refutation::set_search`); the proof still starts from the
//! translation of F, the input formula. The rewriting gives critical
//! formulas, the links, from which the translation of M follows from that
//! of F propositionally; they are part of the proof as any other critical
//! formula. Nothing is taken on trust: the links of each input formula are
//! checked by the RUP checker as soon as they are made, and an input whose
//! check fails keeps its formula (the rewriting of its statements is
//! dropped). A wrong walk costs speed, never a wrong proof.
//!
//! The links come from a walk down F (`Walk`), which meets each quantifier
//! of F with values for the variables of the quantifiers around it, on
//! both sides. Take a quantifier of F, its epsilon term `phi` at those
//! values, and an occurrence of it in M (moved, copied, or turned into the
//! dual quantifier by a negation or an antecedent) with its term `mu` at
//! the values of M's quantifiers around it. Where the quantifier has
//! universal force, the input holds its body at `phi`: the critical formula
//! of `phi` at `mu` gives it at `mu`, and the walk goes on with the
//! variable at `mu` on both sides. Where it has existential force, the walk
//! goes on with the variable at `phi` on both sides, and the critical
//! formula of `mu` at `phi` gives M's body at `mu` from M's body at `phi`.
//! Only the force matters, so dual quantifiers need nothing more; the
//! connectives are left to the propositional check.

use crate::check;
use crate::cnf::Encoder;
use crate::hol::{DEFINITIONS, EXTENSIONALITY, TEMPLATES};
use crate::problem::Problem;
use crate::refutation::{Config, Pair};
use crate::store::{FId, Store, TermId};
use crate::tptp::{EQUALITY_AXIOMS, PForm, PTerm, Role, Statement, free_vars};
use crate::translate::{self, Lifted, Record};
use rustc_hash::{FxHashMap, FxHashSet};

/// The most conflicts spent on checking the links of one input formula.
const CHECK_CONFLICTS: usize = 10_000;

/// The most steps of the walks of one input formula, beyond one per node
/// of its statements: past them, or past the deadline, the input keeps
/// its formula. A step is a node of F with a quantifier of M left to place
/// in it: each copy of a universal quantifier walks only the parts of its
/// body where it places some, so many copies over a large body stay cheap.
/// But a quantifier that floats out of the copies goes with the first copy
/// and with each copy beside it under a disjunction, so twice where it
/// sits beside a later copy: with such quantifiers nested, the walk grows
/// exponentially.
const WALK_STEPS: usize = 10_000;

/// The most size of the links of one input formula, beyond the size of its
/// statements: each link counts the size of the body that its critical
/// formula instantiates (see `size`). Past it, the input keeps its
/// formula. The steps do not bound this size: a copy of a universal
/// quantifier may take a single step, but its link instantiates the whole
/// body, so n copies over a body of size n make links of size n^2, all of
/// which the store keeps and the check encodes.
const LINK_SIZE: usize = 100_000;

/// What the walks of one input formula may still spend.
struct Budget {
    /// The steps left (`WALK_STEPS`).
    steps: usize,
    /// The size left to the links (`LINK_SIZE`).
    size: usize,
}

/// The settings that rewrite the input formulas.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Settings {
    /// Drop `$true` and `$false`, double negations and quantifiers without
    /// their variable, and merge nested conjunctions and disjunctions,
    /// outside the operands of `<=>`, which stay as they are (`simp`).
    pub simp: bool,
    /// Move quantifiers inward (`ms`).
    pub ms: bool,
    /// Keep one direction of a definition whose predicate is used in one
    /// polarity only (`defimp`).
    pub defimp: bool,
}

impl Settings {
    /// Read a setting of a strategy string; false if it is none of these.
    pub fn set(&mut self, s: &str) -> bool {
        match s {
            "simp" => self.simp = true,
            "ms" => self.ms = true,
            "defimp" => self.defimp = true,
            _ => return false,
        }
        true
    }

    /// The settings that `set` reads to make these.
    pub fn settings(&self) -> Vec<String> {
        let all = [(self.simp, "simp"), (self.ms, "ms"), (self.defimp, "defimp")];
        all.iter().filter(|s| s.0).map(|s| s.1.to_string()).collect()
    }

    /// Per statement, its formula rewritten, or `None` if no rewrite
    /// changes it. The statements are closed, with one variable per
    /// quantifier, each with a name of its own (`Apart`).
    fn apply(&self, statements: &[Statement]) -> Vec<Option<PForm>> {
        let weakened = if self.defimp { one_way(statements) } else { vec![None; statements.len()] };
        let rewrite = |(s, w): (&Statement, Option<PForm>)| {
            let mut changed = w.is_some();
            let mut f = w.unwrap_or_else(|| s.form.clone());
            if self.simp {
                f = simplify(f, &mut changed);
            }
            if self.ms {
                f = miniscope(f, &mut changed);
            }
            changed.then_some(f)
        };
        statements.iter().zip(weakened).map(rewrite).collect()
    }
}

/// The polarities of a predicate: it occurs asserted, denied.
const POS: u8 = 1;
const NEG: u8 = 2;

/// A predicate: name and arity.
type Key<'a> = (&'a str, usize);

/// Per statement, if it is the definition of a predicate `p` (see
/// `definition`) that occurs in one polarity only in the other statements
/// (εpic's own axioms and the conjecture included), the definition with
/// one direction left: `p => F` if `p` occurs only positively, or nowhere,
/// `F => p` if only negatively. A model of the problem with it gives one of
/// the problem with the definition, where `p` is read as F: the other
/// statements stay true, as `p` only grows (or shrinks) where they want it
/// to. A predicate with two definitions keeps them: each is the other's
/// use under an equivalence, and so are the predicates of F, so that the
/// definitions weakened together say nothing of each other's predicates.
fn one_way(statements: &[Statement]) -> Vec<Option<PForm>> {
    let heads: Vec<Option<(Key, bool)>> = statements
        .iter()
        .map(|s| if s.role == Role::Conjecture || own(s) { None } else { definition(&s.form) })
        .collect();
    let (mut uses, mut defined) = (FxHashMap::default(), FxHashMap::default());
    for (s, head) in statements.iter().zip(&heads) {
        match head {
            Some((p, _)) => {
                *defined.entry(*p).or_insert(0) += 1;
                polarities(&s.form, 0, Some(*p), &mut uses);
            }
            None => polarities(&s.form, if s.role == Role::Conjecture { -1 } else { 1 }, None, &mut uses),
        }
    }
    let weaken = |(s, head): (&Statement, &Option<(Key, bool)>)| {
        let (p, left) = (*head)?;
        let bits = uses.get(&p).copied().unwrap_or(0);
        let positive = match (bits & NEG == 0, bits & POS == 0) {
            _ if defined[&p] > 1 => return None,
            (true, _) => true,
            (false, true) => false,
            (false, false) => return None,
        };
        Some(implication(&s.form, left, positive))
    };
    statements.iter().zip(&heads).map(weaken).collect()
}

/// The predicate of a definition `! [X1,..,Xn] : (p(X1,..,Xn) <=> F)`, and
/// whether it is on the left (`! [..] : (F <=> p(..))` is one too): the Xi
/// are distinct variables, the free variables of F are among them, and `p`
/// does not occur in F.
fn definition(f: &PForm) -> Option<(Key<'_>, bool)> {
    let mut f = f;
    while let PForm::Forall(_, body) = f {
        f = body;
    }
    let PForm::Iff(a, b) = f else { return None };
    defines(a, b).map(|p| (p, true)).or_else(|| defines(b, a).map(|p| (p, false)))
}

/// The predicate of the atom `a`, if `a <=> f` defines it (see
/// `definition`).
fn defines<'a>(a: &'a PForm, f: &PForm) -> Option<Key<'a>> {
    let PForm::Atom(p, args) = a else { return None };
    let mut vars: Vec<&str> = Vec::new();
    for t in args {
        match t {
            PTerm::Var(x) if !vars.contains(&x.as_str()) => vars.push(x),
            _ => return None,
        }
    }
    let mut free = Vec::new();
    free_vars(f, &mut Vec::new(), &mut free);
    let mut uses = FxHashMap::default();
    polarities(f, 0, None, &mut uses);
    let key = (p.as_str(), args.len());
    (free.iter().all(|x| vars.contains(&x.as_str())) && !uses.contains_key(&key)).then_some(key)
}

/// Add the polarities of the predicates of `f`, of polarity `pol`, to
/// `uses`, but not those of the defined atom `head` of a definition.
fn polarities<'a>(f: &'a PForm, pol: i8, head: Option<Key>, uses: &mut FxHashMap<Key<'a>, u8>) {
    match f {
        PForm::True | PForm::False | PForm::Eq(..) => {}
        PForm::Atom(p, args) => {
            let key = (p.as_str(), args.len());
            if head != Some(key) {
                *uses.entry(key).or_default() |= match pol {
                    1 => POS,
                    -1 => NEG,
                    _ => POS | NEG,
                };
            }
        }
        PForm::Not(a) => polarities(a, -pol, head, uses),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| polarities(x, pol, head, uses)),
        PForm::Imp(a, b) => {
            polarities(a, -pol, head, uses);
            polarities(b, pol, head, uses);
        }
        PForm::Iff(a, b) => {
            polarities(a, 0, head, uses);
            polarities(b, 0, head, uses);
        }
        PForm::Forall(_, b) | PForm::Exists(_, b) => polarities(b, pol, head, uses),
    }
}

/// The definition `f` (see `definition`, `left`: the atom is on the left)
/// with only `p => F` (`positive`) or `F => p` left.
fn implication(f: &PForm, left: bool, positive: bool) -> PForm {
    match f {
        PForm::Forall(vs, body) => PForm::Forall(vs.clone(), Box::new(implication(body, left, positive))),
        PForm::Iff(a, b) => {
            let (atom, other) = if left { (a, b) } else { (b, a) };
            let (a, b) = if positive { (atom, other) } else { (other, atom) };
            PForm::Imp(a.clone(), b.clone())
        }
        _ => unreachable!("not a definition"),
    }
}

/// `f` without `$true` and `$false` (unless it is one of them), double
/// negations and quantifiers without their variable, with nested
/// conjunctions and disjunctions merged; `changed` is set if this changes
/// anything. The operands of an equivalence stay as they are: their
/// quantifiers have both forces, and a quantifier whose body changes needs
/// a link of one force.
fn simplify(f: PForm, changed: &mut bool) -> PForm {
    match f {
        PForm::Not(a) => {
            let a = simplify(*a, changed);
            negation(a, changed)
        }
        PForm::And(xs) => junction(xs, true, changed),
        PForm::Or(xs) => junction(xs, false, changed),
        PForm::Imp(a, b) => match (simplify(*a, changed), simplify(*b, changed)) {
            (PForm::False, _) | (_, PForm::True) => {
                *changed = true;
                PForm::True
            }
            (PForm::True, b) => {
                *changed = true;
                b
            }
            (a, PForm::False) => {
                *changed = true;
                negation(a, changed)
            }
            (a, b) => PForm::Imp(Box::new(a), Box::new(b)),
        },
        PForm::Iff(a, b) => match (*a, *b) {
            (PForm::True, x) | (x, PForm::True) => {
                *changed = true;
                x
            }
            (PForm::False, x) | (x, PForm::False) => {
                *changed = true;
                negation(x, changed)
            }
            (a, b) => PForm::Iff(Box::new(a), Box::new(b)),
        },
        PForm::Forall(vs, body) => quantified(false, vs, simplify(*body, changed), changed),
        PForm::Exists(vs, body) => quantified(true, vs, simplify(*body, changed), changed),
        f => f,
    }
}

/// `~a`, simplified.
fn negation(a: PForm, changed: &mut bool) -> PForm {
    match a {
        PForm::True => {
            *changed = true;
            PForm::False
        }
        PForm::False => {
            *changed = true;
            PForm::True
        }
        PForm::Not(b) => {
            *changed = true;
            *b
        }
        a => PForm::Not(Box::new(a)),
    }
}

/// The conjunction (`and`) or disjunction of `xs`, simplified.
fn junction(xs: Vec<PForm>, and: bool, changed: &mut bool) -> PForm {
    let (unit, zero) = if and { (PForm::True, PForm::False) } else { (PForm::False, PForm::True) };
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        match (simplify(x, changed), and) {
            (PForm::True, true) | (PForm::False, false) => *changed = true,
            (PForm::False, true) | (PForm::True, false) => {
                *changed = true;
                return zero;
            }
            (PForm::And(ys), true) | (PForm::Or(ys), false) => {
                *changed = true;
                out.extend(ys);
            }
            (y, _) => out.push(y),
        }
    }
    match out.len() {
        0 => {
            *changed = true;
            unit
        }
        1 => {
            *changed = true;
            out.pop().expect("one operand")
        }
        _ if and => PForm::And(out),
        _ => PForm::Or(out),
    }
}

/// The quantifier on `vars` over `body`, without the variables that do not
/// occur in it (a quantifier without its variable translates to its body).
fn quantified(exists: bool, vars: Vec<String>, body: PForm, changed: &mut bool) -> PForm {
    let mut free = Vec::new();
    free_vars(&body, &mut Vec::new(), &mut free);
    let n = vars.len();
    let vars: Vec<String> = vars.into_iter().filter(|v| free.contains(v)).collect();
    *changed |= vars.len() < n;
    match (vars.is_empty(), exists) {
        (true, _) => body,
        (false, true) => PForm::Exists(vars, Box::new(body)),
        (false, false) => PForm::Forall(vars, Box::new(body)),
    }
}

/// `f` with its quantifiers moved inward, from the inside out (`push`);
/// `changed` is set if one moves. The operands of an equivalence stay as
/// they are, and no quantifier moves past another.
fn miniscope(f: PForm, changed: &mut bool) -> PForm {
    let mut inward = |exists: bool, vars: Vec<String>, body: PForm| {
        let mut f = miniscope(body, changed);
        for x in vars.into_iter().rev() {
            f = match push(exists, &x, f) {
                Ok(g) => {
                    *changed = true;
                    g
                }
                Err(g) => quantifier(exists, x, g),
            };
        }
        f
    };
    match f {
        PForm::Not(a) => PForm::Not(Box::new(miniscope(*a, changed))),
        PForm::And(xs) => PForm::And(xs.into_iter().map(|x| miniscope(x, changed)).collect()),
        PForm::Or(xs) => PForm::Or(xs.into_iter().map(|x| miniscope(x, changed)).collect()),
        PForm::Imp(a, b) => {
            let a = miniscope(*a, changed);
            PForm::Imp(Box::new(a), Box::new(miniscope(*b, changed)))
        }
        PForm::Forall(vs, body) => inward(false, vs, *body),
        PForm::Exists(vs, body) => inward(true, vs, *body),
        f => f,
    }
}

/// The quantifier on `x` (`exists`, or for all) over `a`, where the
/// quantifiers of `a` are already moved inward, with the quantifier moved
/// into `a`; `Err(a)` if it stays above it. It goes when `x` does not occur
/// in `a`; for all distributes over a conjunction (and exists over a
/// disjunction): a copy of it goes into each operand with `x`; over a
/// disjunction, for all goes over the operands with `x` only (and exists
/// over a conjunction); it goes through a negation as the other quantifier;
/// over an implication with `x` on one side only, into that side, as the
/// other quantifier if it is the antecedent.
fn push(exists: bool, x: &str, a: PForm) -> Result<PForm, PForm> {
    if !occurs(x, &a) {
        return Ok(a);
    }
    match a {
        PForm::And(xs) => junction_push(exists, x, xs, true),
        PForm::Or(xs) => junction_push(exists, x, xs, false),
        // only if it goes further in: alone it changes the epsilon term
        PForm::Not(b) => match push(!exists, x, *b) {
            Ok(c) => Ok(PForm::Not(Box::new(c))),
            Err(b) => Err(PForm::Not(Box::new(b))),
        },
        PForm::Imp(b, c) => match (occurs(x, &b), occurs(x, &c)) {
            (false, _) => Ok(PForm::Imp(b, Box::new(inside(exists, x, *c)))),
            (_, false) => Ok(PForm::Imp(Box::new(inside(!exists, x, *b)), c)),
            _ => Err(PForm::Imp(b, c)),
        },
        a => Err(a),
    }
}

/// The quantifier on `x` over `a`, moved as far in as it goes.
fn inside(exists: bool, x: &str, a: PForm) -> PForm {
    push(exists, x, a).unwrap_or_else(|a| quantifier(exists, x.to_string(), a))
}

/// `push` over the conjunction (`and`) or disjunction of `xs`.
fn junction_push(exists: bool, x: &str, xs: Vec<PForm>, and: bool) -> Result<PForm, PForm> {
    let rebuild = |ys| if and { PForm::And(ys) } else { PForm::Or(ys) };
    if and != exists {
        // a copy in each operand with x
        let ys = xs.into_iter().map(|y| if occurs(x, &y) { inside(exists, x, y) } else { y });
        return Ok(rebuild(ys.collect()));
    }
    let with = xs.iter().filter(|y| occurs(x, y)).count();
    if with == xs.len() {
        return Err(rebuild(xs));
    }
    // one quantifier over the operands with x, in the place of the first
    let (mut group, mut ys) = (Vec::new(), Vec::new());
    let mut place = None;
    for y in xs {
        if occurs(x, &y) {
            place.get_or_insert(ys.len());
            group.push(y);
        } else {
            ys.push(y);
        }
    }
    let group = match group.len() {
        1 => inside(exists, x, group.pop().expect("one operand")),
        _ => quantifier(exists, x.to_string(), rebuild(group)),
    };
    ys.insert(place.expect("an operand with x"), group);
    Ok(rebuild(ys))
}

/// The quantifier on `x` over `body`.
fn quantifier(exists: bool, x: String, body: PForm) -> PForm {
    if exists { PForm::Exists(vec![x], Box::new(body)) } else { PForm::Forall(vec![x], Box::new(body)) }
}

/// Does the variable `x` occur in `f`? (Names are apart: an occurrence is
/// free.)
fn occurs(x: &str, f: &PForm) -> bool {
    fn term(x: &str, t: &PTerm) -> bool {
        match t {
            PTerm::Var(y) => x == y,
            PTerm::App(_, args) => args.iter().any(|a| term(x, a)),
            PTerm::Eps(_, body) => occurs(x, body),
        }
    }
    match f {
        PForm::True | PForm::False => false,
        PForm::Atom(_, args) => args.iter().any(|a| term(x, a)),
        PForm::Eq(a, b) => term(x, a) || term(x, b),
        PForm::Not(a) => occurs(x, a),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().any(|y| occurs(x, y)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => occurs(x, a) || occurs(x, b),
        PForm::Forall(_, b) | PForm::Exists(_, b) => occurs(x, b),
    }
}

/// What the rewriting did, for `--verbose`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// The statements that a rewrite changed.
    pub changed: usize,
    /// Of those, the statements that keep their formula: the check of their
    /// input formula failed.
    pub fallback: usize,
    /// The links that give the formulas of the search.
    pub links: usize,
}

/// The input formulas as the search of a strategy reads them.
pub struct Rewritten {
    /// The statements, those rewritten with their new formula.
    pub statements: Vec<Statement>,
    /// Per input formula of the problem, the formula that the search reads.
    pub search: Vec<FId>,
    /// (epsilon term, witness, critical formula): the links, with which the
    /// input formulas give those of `search`.
    pub links: Vec<(TermId, TermId, FId)>,
    pub counts: Counts,
}

impl Rewritten {
    /// As `Problem::lift`, for the formulas of the search.
    pub fn lift(&self, st: &mut Store) -> Option<Vec<Lifted>> {
        let lifted = translate::lift(st, &self.statements, None).ok()?;
        let matches =
            lifted.len() == self.search.len() && lifted.iter().zip(&self.search).all(|(l, &f)| l.orig == f);
        matches.then_some(lifted)
    }
}

/// The input formulas of `problem` rewritten by the settings `s`, in `st`;
/// `None` without such a setting, and in problems whose formulas are not
/// rewritten: higher-order ones, and those with epsilon terms.
pub fn rewrite(st: &mut Store, problem: &Problem, s: Settings, config: &Config) -> Option<Rewritten> {
    if s == Settings::default() {
        return None;
    }
    rewrite_with(st, problem, config, |statements| s.apply(statements))
}

/// The same, where `rewrite` gives the new formulas (see `Settings::apply`).
fn rewrite_with(
    st: &mut Store,
    problem: &Problem,
    config: &Config,
    rewrite: impl FnOnce(&[Statement]) -> Vec<Option<PForm>>,
) -> Option<Rewritten> {
    // the variables of a higher-order problem have types, and an epsilon
    // term of the input has one parameter per occurrence
    if problem.sorts.is_some() || st.per_occurrence {
        return None;
    }
    let mut next = 0;
    let before: Vec<Statement> = {
        let mut apart = Apart::new(&mut next);
        let renamed = |s: &Statement| Statement { form: apart.form(&closed(&s.form)), ..s.clone() };
        problem.statements.iter().map(renamed).collect()
    };
    let mut after = rewrite(&before);
    after.resize(before.len(), None);
    // copies of a quantifier get names of their own
    let mut origin = FxHashMap::default();
    for (s, m) in problem.statements.iter().zip(after.iter_mut()) {
        if own(s) {
            *m = None;
        } else if let Some(f) = m {
            let mut apart = Apart::new(&mut next);
            *f = apart.form(f);
            origin.extend(apart.origin);
        }
    }
    Some(certify(st, problem, &before, after, &origin, config))
}

/// Is the statement one of εpic's own axioms (equality, the encoding of a
/// higher-order problem)? They are never rewritten.
fn own(s: &Statement) -> bool {
    [EQUALITY_AXIOMS, DEFINITIONS, EXTENSIONALITY, TEMPLATES].contains(&&*s.file)
}

/// The formula with its free variables universally quantified, as the
/// translation reads it.
fn closed(f: &PForm) -> PForm {
    let mut fv = Vec::new();
    free_vars(f, &mut Vec::new(), &mut fv);
    if fv.is_empty() { f.clone() } else { PForm::Forall(fv, Box::new(f.clone())) }
}

/// Renames quantified variables apart: each quantifier gets one variable,
/// and a variable whose name was already bound gets a new name `$qN`.
/// Neither changes the translation of a formula.
struct Apart<'a> {
    /// The number of the next new name.
    next: &'a mut usize,
    /// The names bound so far.
    seen: FxHashSet<String>,
    /// Each new name, with the name it replaces.
    origin: FxHashMap<String, String>,
    /// The variables in scope: their names, and their new names.
    scope: Vec<(String, String)>,
}

impl<'a> Apart<'a> {
    fn new(next: &'a mut usize) -> Self {
        Apart { next, seen: FxHashSet::default(), origin: FxHashMap::default(), scope: Vec::new() }
    }

    fn bind(&mut self, x: &str) -> String {
        let y = if self.seen.insert(x.to_string()) {
            x.to_string()
        } else {
            let y = format!("$q{}", *self.next);
            *self.next += 1;
            self.seen.insert(y.clone());
            self.origin.insert(y.clone(), x.to_string());
            y
        };
        self.scope.push((x.to_string(), y.clone()));
        y
    }

    fn term(&mut self, t: &PTerm) -> PTerm {
        match t {
            PTerm::Var(x) => match self.scope.iter().rev().find(|b| b.0 == *x) {
                Some(b) => PTerm::Var(b.1.clone()),
                None => t.clone(),
            },
            PTerm::App(f, args) => PTerm::App(f.clone(), args.iter().map(|a| self.term(a)).collect()),
            PTerm::Eps(x, body) => {
                let y = self.bind(x);
                let body = self.form(body);
                self.scope.pop();
                PTerm::Eps(y, Box::new(body))
            }
        }
    }

    fn form(&mut self, f: &PForm) -> PForm {
        match f {
            PForm::True | PForm::False => f.clone(),
            PForm::Atom(p, args) => PForm::Atom(p.clone(), args.iter().map(|a| self.term(a)).collect()),
            PForm::Eq(a, b) => PForm::Eq(self.term(a), self.term(b)),
            PForm::Not(a) => PForm::Not(Box::new(self.form(a))),
            PForm::And(xs) => PForm::And(xs.iter().map(|x| self.form(x)).collect()),
            PForm::Or(xs) => PForm::Or(xs.iter().map(|x| self.form(x)).collect()),
            PForm::Imp(a, b) => PForm::Imp(Box::new(self.form(a)), Box::new(self.form(b))),
            PForm::Iff(a, b) => PForm::Iff(Box::new(self.form(a)), Box::new(self.form(b))),
            PForm::Forall(vs, body) | PForm::Exists(vs, body) => {
                let ys: Vec<String> = vs.iter().map(|v| self.bind(v)).collect();
                let mut out = self.form(body);
                self.scope.truncate(self.scope.len() - vs.len());
                for y in ys.into_iter().rev() {
                    out = match f {
                        PForm::Forall(..) => PForm::Forall(vec![y], Box::new(out)),
                        _ => PForm::Exists(vec![y], Box::new(out)),
                    };
                }
                out
            }
        }
    }
}

/// The input formulas with the statements of `before` (renamed apart) that
/// `after` rewrites, where the links of each input formula pass the check;
/// those of the other inputs keep their formula. `origin` gives the name
/// in `before` of each quantifier that `Apart` renamed in `after`.
fn certify(
    st: &mut Store,
    problem: &Problem,
    before: &[Statement],
    mut after: Vec<Option<PForm>>,
    origin: &FxHashMap<String, String>,
    config: &Config,
) -> Rewritten {
    let mut counts = Counts { changed: after.iter().filter(|m| m.is_some()).count(), ..Default::default() };
    let mut search: Vec<FId> = problem.inputs.iter().map(|i| i.form).collect();
    let mut links = Links::default();
    let mut accepted = vec![false; problem.inputs.len()];
    // the statements of the input formulas that a rewrite changed
    let mut input_of = vec![0; before.len()];
    for (i, input) in problem.inputs.iter().enumerate() {
        for &k in &input.sources {
            input_of[k] = i;
        }
    }
    let mut touched = vec![false; problem.inputs.len()];
    for (k, m) in after.iter().enumerate() {
        touched[input_of[k]] |= m.is_some();
    }
    let sub: Vec<usize> = (0..before.len()).filter(|&k| touched[input_of[k]]).collect();
    if !sub.is_empty() {
        let f_side: Vec<Statement> = sub.iter().map(|&k| before[k].clone()).collect();
        let m_side: Vec<Statement> = sub
            .iter()
            .map(|&k| match &after[k] {
                Some(m) => Statement { form: m.clone(), ..before[k].clone() },
                None => before[k].clone(),
            })
            .collect();
        let translated = translate::translate_recorded(st, &f_side)
            .and_then(|f| Ok((f, translate::translate_recorded(st, &m_side)?)));
        let ((f_inputs, f_records), (m_inputs, m_records)) = match translated {
            Ok(t) if t.0.0.len() == t.1.0.len() => t,
            _ => Default::default(),
        };
        let (f_records, m_records) = (by_name(f_records), by_name(m_records));
        for (f, m) in f_inputs.iter().zip(&m_inputs) {
            let i = input_of[sub[f.sources[0]]];
            let mut mine = Links::default();
            // the walks of the statements of an input share its budget
            let n: usize = f.sources.iter().map(|&j| size(&before[sub[j]].form)).sum();
            let mut budget = Budget { steps: WALK_STEPS + n, size: LINK_SIZE + n };
            // the renamed statements must give the input formula itself
            let walked = f.form == problem.inputs[i].form
                && f.sources.iter().all(|&j| {
                    let k = sub[j];
                    let pol = if before[k].role == Role::Conjecture { -1 } else { 1 };
                    let Some(m) = &after[k] else { return true };
                    let walk = Walk::new(
                        st,
                        &before[k].form,
                        m,
                        pol,
                        origin,
                        &f_records,
                        &m_records,
                        &mut mine,
                        &mut budget,
                        config,
                    );
                    walk.is_some_and(|mut w| w.run().is_some())
                });
            if walked && certified(st, f.form, &mine.all, m.form, config) {
                search[i] = m.form;
                links.extend(mine);
                accepted[i] = true;
            }
        }
    }
    // the statements of the other inputs keep their formula
    for (k, m) in after.iter_mut().enumerate() {
        if m.is_some() && !accepted[input_of[k]] {
            *m = None;
            counts.fallback += 1;
        }
    }
    counts.links = links.all.len();
    let statements = problem
        .statements
        .iter()
        .zip(after)
        .map(|(s, m)| match m {
            Some(form) => Statement { form, ..s.clone() },
            None => s.clone(),
        })
        .collect();
    Rewritten { statements, search, links: links.all, counts }
}

/// The number of connectives, quantifiers and atoms of `f`: the steps of
/// a walk down `f` that meets each of them once.
fn size(f: &PForm) -> usize {
    1 + match f {
        PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => 0,
        PForm::Not(a) | PForm::Forall(_, a) | PForm::Exists(_, a) => size(a),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().map(size).sum(),
        PForm::Imp(a, b) | PForm::Iff(a, b) => size(a) + size(b),
    }
}

/// The records of a translation by the names of their variables.
fn by_name(records: Vec<Record>) -> FxHashMap<String, (u32, TermId)> {
    records.into_iter().map(|(name, v, e)| (name, (v, e))).collect()
}

/// Do `before` and `links` give `after`? Yes if the RUP checker refutes
/// them with the negation of `after`; no past the deadline, which the
/// encoding reads before each link.
fn certified(st: &Store, before: FId, links: &[(TermId, TermId, FId)], after: FId, config: &Config) -> bool {
    let mut enc = Encoder::new();
    enc.assert(st, before, true, None);
    for l in links {
        if config.expired() {
            return false;
        }
        enc.assert(st, l.2, true, None);
    }
    enc.assert(st, after, false, None);
    check::refute(&enc.out, CHECK_CONFLICTS, &|| config.expired()).is_some()
}

/// Links without repetition, in the order they are made.
#[derive(Default)]
struct Links {
    all: Vec<(TermId, TermId, FId)>,
    seen: FxHashSet<Pair>,
}

impl Links {
    /// The critical formula of `e` at `t`, unless the terms are the same or
    /// it is already made. Its body has size `size`, which it takes from
    /// `left`: `None` past it.
    fn add(&mut self, st: &mut Store, e: TermId, t: TermId, size: usize, left: &mut usize) -> Option<()> {
        if e != t && !self.seen.contains(&(e, t)) {
            *left = left.checked_sub(size)?;
            self.seen.insert((e, t));
            let f = st.critical(e, t);
            self.all.push((e, t, f));
        }
        Some(())
    }

    fn extend(&mut self, other: Links) {
        for l in other.all {
            if self.seen.insert((l.0, l.1)) {
                self.all.push(l);
            }
        }
    }
}

/// A quantifier of a formula, with one variable.
struct Quantifier {
    name: String,
    exists: bool,
    /// Its polarity: 1 asserted, -1 denied, 0 under an equivalence.
    pol: i8,
    /// The end of the quantifiers inside it, which follow it in preorder.
    end: usize,
    /// The size of its body (see `size`).
    size: usize,
}

/// The quantifiers of `f` in preorder, where `f` has polarity `pol`; the
/// size of `f` (see `size`).
fn quantifiers(f: &PForm, pol: i8, out: &mut Vec<Quantifier>) -> usize {
    1 + match f {
        PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => 0,
        PForm::Not(a) => quantifiers(a, -pol, out),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().map(|x| quantifiers(x, pol, out)).sum(),
        PForm::Imp(a, b) => quantifiers(a, -pol, out) + quantifiers(b, pol, out),
        PForm::Iff(a, b) => quantifiers(a, 0, out) + quantifiers(b, 0, out),
        PForm::Forall(vs, body) | PForm::Exists(vs, body) => {
            let start = out.len();
            let exists = matches!(f, PForm::Exists(..));
            out.extend(vs.iter().map(|v| Quantifier { name: v.clone(), exists, pol, end: 0, size: 0 }));
            let size = quantifiers(body, pol, out);
            let end = out.len();
            for q in &mut out[start..start + vs.len()] {
                q.end = end;
                q.size = size;
            }
            size
        }
    }
}

/// Does a quantifier of this kind at this polarity have universal force?
fn universal(exists: bool, pol: i8) -> bool {
    exists == (pol < 0)
}

/// A connective or a quantifier of a formula, for `Walk::shared`.
struct Node {
    /// The node of which it is an operand, if any.
    parent: Option<usize>,
    /// Is it a conjunction in force: `&` asserted, `|` or `=>` denied?
    conjunction: bool,
    /// The quantifiers in it, itself included, in the preorder of
    /// `quantifiers`: their start and end.
    quantifiers: (usize, usize),
}

/// The connectives and quantifiers of `f`, of polarity `pol`, in `out`
/// (`parent` is the node of which `f` is an operand), and in `of` the node
/// of each quantifier, in the preorder of `quantifiers`.
fn nodes(f: &PForm, pol: i8, parent: Option<usize>, out: &mut Vec<Node>, of: &mut Vec<usize>) {
    let conjunction = match f {
        PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => return,
        PForm::And(_) => pol > 0,
        PForm::Or(_) | PForm::Imp(..) => pol < 0,
        _ => false,
    };
    let me = out.len();
    let start = of.len();
    out.push(Node { parent, conjunction, quantifiers: (start, start) });
    let mut operand = |f: &PForm, pol: i8, of: &mut Vec<usize>| nodes(f, pol, Some(me), out, of);
    match f {
        PForm::Not(a) => operand(a, -pol, of),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| operand(x, pol, of)),
        PForm::Imp(a, b) => {
            operand(a, -pol, of);
            operand(b, pol, of);
        }
        PForm::Iff(a, b) => {
            operand(a, 0, of);
            operand(b, 0, of);
        }
        PForm::Forall(vs, body) | PForm::Exists(vs, body) => {
            of.extend(vs.iter().map(|_| me));
            operand(body, pol, of);
        }
        _ => {}
    }
    out[me].quantifiers.1 = of.len();
}

/// A subformula of F, for `Walk::form`.
struct Part<'a> {
    form: &'a PForm,
    /// The first subformula outside it, after it in preorder.
    next: usize,
    /// The quantifiers in it, in the preorder of `quantifiers`: their
    /// start and end.
    quantifiers: (usize, usize),
    /// Of a conjunction or a disjunction, the start and end of its
    /// operands in the list of operands of `parts`.
    operands: (usize, usize),
}

/// The subformulas of `f`, `f` included, in preorder in `out`, where
/// `count` is the number of quantifiers before `f`; in `operands`, those
/// of each conjunction and disjunction, in order.
fn parts<'a>(f: &'a PForm, out: &mut Vec<Part<'a>>, operands: &mut Vec<usize>, count: &mut usize) {
    let me = out.len();
    out.push(Part { form: f, next: 0, quantifiers: (*count, 0), operands: (0, 0) });
    match f {
        PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => {}
        PForm::Not(a) => parts(a, out, operands, count),
        PForm::And(xs) | PForm::Or(xs) => {
            // its operands take one run of the list, before the runs of
            // their own operands
            let first = operands.len();
            operands.resize(first + xs.len(), 0);
            out[me].operands = (first, operands.len());
            for (k, x) in xs.iter().enumerate() {
                operands[first + k] = out.len();
                parts(x, out, operands, count);
            }
        }
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            parts(a, out, operands, count);
            parts(b, out, operands, count);
        }
        PForm::Forall(vs, body) | PForm::Exists(vs, body) => {
            *count += vs.len();
            parts(body, out, operands, count);
        }
    }
    out[me].next = out.len();
    out[me].quantifiers.1 = *count;
}

/// The quantifiers of M that a walk may meet, for `Walk::form`.
struct May {
    /// Per quantifier of M: may the walk meet it?
    m: Vec<bool>,
    /// The places of the quantifiers of F with an occurrence that the walk
    /// may meet, in order: those in the subformula walked, at least.
    places: Vec<usize>,
}

impl May {
    /// The first of `places` from `start` to before `end`, by a binary
    /// search.
    fn first(&self, start: usize, end: usize) -> Option<usize> {
        let k = self.places.partition_point(|&p| p < start);
        self.places.get(k).copied().filter(|&p| p < end)
    }
}

/// The walk down a statement F that gives the links to its rewriting M.
struct Walk<'a> {
    st: &'a mut Store,
    /// The subformulas of F, in preorder, the operands of its conjunctions
    /// and disjunctions (see `parts`), and its polarity.
    f_parts: Vec<Part<'a>>,
    f_operands: Vec<usize>,
    pol: i8,
    /// The records of the translations of F and of M, by name.
    f_records: &'a FxHashMap<String, (u32, TermId)>,
    m_records: &'a FxHashMap<String, (u32, TermId)>,
    /// Per quantifier of F, by name: its place in the preorder of F's
    /// quantifiers, and the end of those inside it.
    f_place: FxHashMap<String, (usize, usize)>,
    /// The quantifiers of M, in preorder.
    m_quantifiers: Vec<Quantifier>,
    /// Per quantifier of M, the place of the quantifier of F it comes from.
    from: Vec<usize>,
    /// Per quantifier of F, in preorder: its occurrences in M, in order.
    occurrences: Vec<Vec<usize>>,
    /// The values of the variables of F, and of those of M: the two
    /// translations number their variables alike, so they need two maps.
    f_values: FxHashMap<u32, TermId>,
    m_values: FxHashMap<u32, TermId>,
    /// The connectives and quantifiers of M, and per quantifier of M its
    /// node (see `nodes`).
    m_nodes: Vec<Node>,
    node_of: Vec<usize>,
    /// Per quantifier of M: has the walk met it?
    met: Vec<bool>,
    links: &'a mut Links,
    /// What the walks of the input formula may still spend, and the
    /// deadline.
    budget: &'a mut Budget,
    config: &'a Config,
}

impl<'a> Walk<'a> {
    /// The walk from `f`, of polarity `pol`, to `m`, where `origin` gives
    /// the quantifier of F of each renamed quantifier of M, with what is
    /// left of `budget` and the deadline of `config`. `None` if some
    /// quantifier of M comes from none of F.
    #[allow(clippy::too_many_arguments)]
    fn new(
        st: &'a mut Store,
        f: &'a PForm,
        m: &PForm,
        pol: i8,
        origin: &FxHashMap<String, String>,
        f_records: &'a FxHashMap<String, (u32, TermId)>,
        m_records: &'a FxHashMap<String, (u32, TermId)>,
        links: &'a mut Links,
        budget: &'a mut Budget,
        config: &'a Config,
    ) -> Option<Self> {
        let mut fq = Vec::new();
        quantifiers(f, pol, &mut fq);
        let mut occurrences = vec![Vec::new(); fq.len()];
        let f_place: FxHashMap<String, (usize, usize)> =
            fq.into_iter().enumerate().map(|(i, q)| (q.name, (i, q.end))).collect();
        let (mut f_parts, mut f_operands) = (Vec::new(), Vec::new());
        parts(f, &mut f_parts, &mut f_operands, &mut 0);
        let mut m_quantifiers = Vec::new();
        quantifiers(m, pol, &mut m_quantifiers);
        let mut from = Vec::with_capacity(m_quantifiers.len());
        for (j, q) in m_quantifiers.iter().enumerate() {
            let place = f_place.get(origin.get(&q.name).unwrap_or(&q.name))?.0;
            from.push(place);
            occurrences[place].push(j);
        }
        let (mut m_nodes, mut node_of) = (Vec::new(), Vec::new());
        nodes(m, pol, None, &mut m_nodes, &mut node_of);
        let met = vec![false; m_quantifiers.len()];
        Some(Walk {
            st,
            f_parts,
            f_operands,
            pol,
            f_records,
            m_records,
            f_place,
            m_quantifiers,
            from,
            occurrences,
            f_values: FxHashMap::default(),
            m_values: FxHashMap::default(),
            m_nodes,
            node_of,
            met,
            links,
            budget,
            config,
        })
    }

    /// Walk down F; `None` if the walk fails, runs out of its budget or
    /// past the deadline, or leaves a quantifier of M unmet.
    fn run(&mut self) -> Option<()> {
        let all = self.may(vec![true; self.m_quantifiers.len()], (0, self.occurrences.len()));
        self.form(0, self.pol, &all)?;
        self.met.iter().all(|&m| m).then_some(())
    }

    /// The quantifiers of M marked in `m`, with the places from `start` to
    /// before `end` of the quantifiers of F that have an occurrence there.
    fn may(&self, m: Vec<bool>, (start, end): (usize, usize)) -> May {
        let places = (start..end).filter(|&p| self.occurrences[p].iter().any(|&o| m[o])).collect();
        May { m, places }
    }

    /// The operand of the conjunction or disjunction `i` of F whose
    /// quantifiers hold the place `p`: the last one that starts at `p` or
    /// before, by a binary search.
    fn operand(&self, i: usize, p: usize) -> usize {
        let (start, end) = self.f_parts[i].operands;
        let operands = &self.f_operands[start..end];
        operands[operands.partition_point(|&o| self.f_parts[o].quantifiers.0 <= p) - 1]
    }

    /// The value of the epsilon term `open` at the values of F's variables
    /// (`f_side`) or of M's; `None` if it is not closed.
    fn value(&mut self, open: TermId, f_side: bool) -> Option<TermId> {
        let values = if f_side { &self.f_values } else { &self.m_values };
        let t = self.st.subst_term(open, &|v| values.get(&v).copied(), &mut FxHashMap::default());
        self.st.is_ground(t).then_some(t)
    }

    /// Walk down the subformula `i` of F (see `parts`), of polarity `pol`,
    /// where `may` holds the quantifiers of M that its quantifiers may
    /// meet. A subformula where they meet none gives no link and meets
    /// nothing: the walk skips it, without a step. It finds the others
    /// from the places of `may` by binary searches, and never looks at the
    /// operands it skips: a step costs no more on a large conjunction or
    /// disjunction.
    fn form(&mut self, i: usize, pol: i8, may: &May) -> Option<()> {
        let (start, end) = self.f_parts[i].quantifiers;
        if may.first(start, end).is_none() {
            return Some(());
        }
        if self.budget.steps == 0 || self.config.expired() {
            return None;
        }
        self.budget.steps -= 1;
        // the first operand is the subformula after f, and the second one
        // the first after the subformulas of the first
        let (f, a) = (self.f_parts[i].form, i + 1);
        match f {
            PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => Some(()),
            PForm::Not(_) => self.form(a, -pol, may),
            PForm::And(_) | PForm::Or(_) => {
                // the operands with a place of `may`, in order
                let mut from = start;
                while let Some(p) = may.first(from, end) {
                    let o = self.operand(i, p);
                    self.form(o, pol, may)?;
                    from = self.f_parts[o].quantifiers.1;
                }
                Some(())
            }
            PForm::Imp(..) => {
                self.form(a, -pol, may)?;
                self.form(self.f_parts[a].next, pol, may)
            }
            PForm::Iff(..) => {
                self.form(a, 0, may)?;
                self.form(self.f_parts[a].next, 0, may)
            }
            PForm::Forall(vs, _) | PForm::Exists(vs, _) => {
                let [x] = &vs[..] else { return None };
                self.quantifier(x, matches!(f, PForm::Exists(..)), a, pol, may)
            }
        }
    }

    /// The quantifier of F on `x`, whose body is the subformula `body`, as
    /// `form`.
    fn quantifier(&mut self, x: &str, exists: bool, body: usize, pol: i8, may: &May) -> Option<()> {
        let &(v, open) = self.f_records.get(x)?;
        let phi = self.value(open, true)?;
        let place = *self.f_place.get(x)?;
        let occ: Vec<usize> = self.occurrences[place.0].iter().copied().filter(|&m| may.m[m]).collect();
        if occ.is_empty() {
            // the rewriting dropped it (a quantifier without its variable),
            // or its occurrences go with another copy (`shared`)
            self.f_values.insert(v, phi);
            return self.form(body, pol, may);
        }
        let mut mus = Vec::with_capacity(occ.len());
        for &m in &occ {
            let &(w, open) = self.m_records.get(&self.m_quantifiers[m].name)?;
            mus.push((w, self.value(open, false)?));
            self.met[m] = true;
        }
        let mut rest = may.m.clone();
        for &m in &occ {
            rest[m] = false;
        }
        // the places of the quantifiers of F in the body
        let inner = (place.0 + 1, place.1);
        let pols: Vec<i8> = occ.iter().map(|&m| self.m_quantifiers[m].pol).collect();
        if pol == 0 && pols.iter().all(|&p| p == 0) {
            // under an equivalence in F and in M: of both forces, so the
            // terms must be the same
            if mus.iter().any(|&(_, mu)| mu != phi) {
                return None;
            }
            self.f_values.insert(v, phi);
            for &(w, _) in &mus {
                self.m_values.insert(w, phi);
            }
            let rest = self.may(rest, inner);
            return self.below(body, 0, &rest, place, &occ, phi == mus[0].1);
        }
        if pols.contains(&0) {
            return None;
        }
        let force = match pol {
            0 => universal(self.m_quantifiers[occ[0]].exists, pols[0]),
            _ => universal(exists, pol),
        };
        if occ.iter().any(|&m| universal(self.m_quantifiers[m].exists, self.m_quantifiers[m].pol) != force) {
            return None;
        }
        if force {
            // each copy at its own term, with the quantifiers that float out
            // of every copy, and none of those inside the other copies: the
            // first copy takes every float, the others only the floats that
            // they share a disjunction with (see `shared`)
            let floats = if occ.len() > 1 { self.floats(&occ, &rest) } else { Vec::new() };
            // the critical formulas of F's term instantiate F's body
            let size = self.f_parts[body].next - body;
            for (k, &m) in occ.iter().enumerate() {
                let (w, mu) = mus[k];
                self.links.add(self.st, phi, mu, size, &mut self.budget.size)?;
                self.f_values.insert(v, mu);
                self.m_values.insert(w, mu);
                let mut mine = rest.clone();
                for &o in occ.iter().filter(|&&o| o != m) {
                    mine[o + 1..self.m_quantifiers[o].end].fill(false);
                }
                if k > 0 {
                    let shared = self.shared(m);
                    for (o, (&float, &s)) in mine.iter_mut().zip(floats.iter().zip(&shared)) {
                        *o &= !float || s;
                    }
                }
                let mine = self.may(mine, inner);
                self.below(body, pol, &mine, place, &[m], mu == phi)?;
            }
            Some(())
        } else {
            self.f_values.insert(v, phi);
            // those of M's terms instantiate M's bodies
            for (&(w, mu), &m) in mus.iter().zip(&occ) {
                self.links.add(self.st, mu, phi, self.m_quantifiers[m].size, &mut self.budget.size)?;
                self.m_values.insert(w, phi);
            }
            let rest = self.may(rest, inner);
            self.below(body, pol, &rest, place, &occ, mus[0].1 == phi)
        }
    }

    /// The quantifiers of M in `rest` that float out of every copy in `occ`
    /// (the occurrences of a quantifier of universal force): those outside
    /// the copies, with the quantifiers inside them.
    fn floats(&self, occ: &[usize], rest: &[bool]) -> Vec<bool> {
        let mut floats = rest.to_vec();
        for &m in occ {
            floats[m + 1..self.m_quantifiers[m].end].fill(false);
        }
        floats
    }

    /// The quantifiers of M whose last common node with the quantifier `m`
    /// of M is not a conjunction in force, but a disjunction, an
    /// implication, an equivalence, a negation or a quantifier: they may
    /// share a clause with `m`. A float of a universal quantifier goes with
    /// its first copy, and with the copies it shares a disjunction with.
    /// Why this is enough: read M in conjunctive normal form, with the
    /// copies and the floats as atoms. `miniscope` joins the copies by
    /// conjunctions, so a clause has at most one copy. With one, its floats
    /// are shared with that copy and go with it, and the instance of F's
    /// body at that copy's term gives the clause; without, its floats all
    /// go with the first copy, whose instance gives it. So the first copy
    /// takes even the floats shared with others: in `a(X) & ((Q & c(X)) |
    /// Q')`, Q' is shared with the copy of c(X) only, but the clause of Q
    /// and Q' has no copy and needs both at the copy of a(X). (Another M
    /// may fail the check, and keep its input formula.)
    fn shared(&self, m: usize) -> Vec<bool> {
        let mut shared = vec![false; self.m_quantifiers.len()];
        // the quantifiers whose last common node with m is the node a
        let mut child = self.node_of[m];
        while let Some(a) = self.m_nodes[child].parent {
            if !self.m_nodes[a].conjunction {
                let (outer, inner) = (self.m_nodes[a].quantifiers, self.m_nodes[child].quantifiers);
                shared[outer.0..inner.0].fill(true);
                shared[inner.1..outer.1].fill(true);
            }
            child = a;
        }
        shared
    }

    /// Walk down the subformula `body` of F, the body of the quantifier of
    /// F at `place` (see `f_place`) whose occurrences in M are `occ`; but
    /// with one occurrence whose term is that of F (`same`), and no
    /// quantifier of M from inside F's quantifier outside it, the bodies
    /// are the same formula: no links are needed below, and the
    /// quantifiers inside the occurrence are met.
    fn below(
        &mut self,
        body: usize,
        pol: i8,
        may: &May,
        place: (usize, usize),
        occ: &[usize],
        same: bool,
    ) -> Option<()> {
        if let ([m], true) = (occ, same) {
            let inside = m + 1..self.m_quantifiers[*m].end;
            let from_inside = |o: usize| (place.0 + 1..place.1).contains(&self.from[o]);
            let alone = (0..self.m_quantifiers.len())
                .all(|o| if inside.contains(&o) { from_inside(o) } else { !(may.m[o] && from_inside(o)) });
            if alone {
                self.met[inside].fill(true);
                return Some(());
            }
        }
        self.form(body, pol, may)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tptp::formula;
    use std::sync::Arc;
    use std::time::Instant;

    fn statement(name: &str, role: Role, src: &str) -> Statement {
        let role_name = if role == Role::Conjecture { "conjecture" } else { "axiom" };
        Statement {
            name: name.into(),
            role,
            form: formula(src),
            role_name: role_name.into(),
            cnf: false,
            file: Arc::from("test"),
            thf: None,
            written: None,
        }
    }

    fn config() -> Config {
        Config { deadline: None, certify: true, minimize: false, trace: false, cax: false }
    }

    /// The problem of the axioms and the conjecture, in a new store.
    fn problem(axioms: &[&str], conjecture: Option<&str>) -> (Store, Problem) {
        let mut statements: Vec<Statement> =
            axioms.iter().enumerate().map(|(k, a)| statement(&format!("a{k}"), Role::Axiom, a)).collect();
        statements.extend(conjecture.map(|c| statement("goal", Role::Conjecture, c)));
        let mut st = Store::new();
        let problem = Problem::new("test".into(), statements, None, &mut st).ok().expect("a problem");
        (st, problem)
    }

    /// The rewriting where `after` gives the new formula of some
    /// statements, written with the names of `before` (which must already
    /// be apart).
    fn rewritten(st: &mut Store, problem: &Problem, after: &[(usize, &str)]) -> Rewritten {
        let after = after.to_vec();
        rewrite_with(st, problem, &config(), |before| {
            let mut out = vec![None; before.len()];
            for (k, m) in after {
                out[k] = Some(formula(m));
            }
            out
        })
        .expect("first-order")
    }

    /// The rewriting passes its check, with `links` links, and the search
    /// reads the translation of the new formulas.
    fn passes(axioms: &[&str], conjecture: Option<&str>, after: &[(usize, &str)], links: usize) {
        let (mut st, problem) = problem(axioms, conjecture);
        let r = rewritten(&mut st, &problem, after);
        assert_eq!(r.counts, Counts { changed: after.len(), fallback: 0, links }, "{after:?}");
        let again = translate::translate(&mut st, &r.statements, None).unwrap();
        assert_eq!(r.search, again.iter().map(|i| i.form).collect::<Vec<_>>());
        assert!(r.lift(&mut st).is_some());
        for (i, input) in problem.inputs.iter().enumerate() {
            let changed = input.sources.iter().any(|k| after.iter().any(|a| a.0 == *k));
            assert_eq!(r.search[i] != input.form, changed);
        }
    }

    #[test]
    fn the_record_of_a_quantifier_is_its_open_epsilon_term() {
        let mut st = Store::new();
        let s = statement("a", Role::Axiom, "? [X] : p(X)");
        let (inputs, records) = translate::translate_recorded(&mut st, &[s]).unwrap();
        assert_eq!(records.len(), 1);
        let (name, v, e) = records[0].clone();
        assert_eq!(name, "X");
        let x = st.var(v);
        let p = st.sym("p", 1, true);
        let atom = st.atom(p, vec![x]);
        let body = st.f_atom(atom);
        assert_eq!(e, st.epsilon(v, body, false));
        let pe = st.atom(p, vec![e]);
        assert_eq!(inputs[0].form, st.f_atom(pe));
        // inner terms have the outer variables free
        let s = statement("b", Role::Axiom, "! [Y] : ? [Z] : q(Y, Z)");
        let (_, records) = translate::translate_recorded(&mut st, &[s]).unwrap();
        let names: Vec<&str> = records.iter().map(|r| &*r.0).collect();
        assert_eq!(names, ["Z", "Y"]);
        assert!(!st.is_ground(records[0].2) && st.is_ground(records[1].2));
    }

    /// The miniscoped axiom of `examples/miniscope.p`: links (e1, d) and
    /// (c, e0(d)).
    #[test]
    fn a_quantifier_moves_inward() {
        let ax = ["! [Y] : ? [X] : (p(X) | q(Y))", "~ q(a)"];
        passes(&ax, Some("? [X] : p(X)"), &[(0, "(? [X] : p(X)) | (! [Y] : q(Y))")], 2);
    }

    /// In an existential copy, the variable of M takes F's witness.
    #[test]
    fn a_copy_takes_the_witness() {
        let ax = ["? [X] : ! [Z] : (r(X,Z) | q)", "~ q"];
        passes(&ax, Some("? [U] : ! [V] : r(U,V)"), &[(0, "(? [X] : ! [Z] : r(X,Z)) | q")], 2);
    }

    /// The drinker, a conjecture: the links alone refute it.
    #[test]
    fn the_drinker_is_walked_denied() {
        passes(&[], Some("? [X] : ! [Y] : (p(X) => p(Y))"), &[(0, "(! [X] : p(X)) => (! [Y] : p(Y))")], 2);
    }

    /// A quantifier that floats out of both copies of a universal one, and
    /// sits beside one under a disjunction, is walked with each.
    #[test]
    fn a_floating_quantifier_goes_with_every_copy() {
        let f = "! [X] : (a(X) & ! [Y] : (b(X) | c(Y)))";
        passes(&[f], None, &[(0, "(! [X] : a(X)) & ((! [X] : b(X)) | (! [Y] : c(Y)))")], 4);
    }

    /// Without the link of the floating quantifier in the last copy, the
    /// check fails.
    #[test]
    fn the_check_needs_every_copy_of_a_floating_quantifier() {
        let (mut st, problem) = problem(&["! [X] : (a(X) & ! [Y] : (b(X) | c(Y)))"], None);
        let r = rewritten(&mut st, &problem, &[(0, "(! [X] : a(X)) & ((! [X] : b(X)) | (! [Y] : c(Y)))")]);
        let (before, after) = (problem.inputs[0].form, r.search[0]);
        assert!(certified(&st, before, &r.links, after, &config()));
        assert!(!certified(&st, before, &r.links[..3], after, &config()));
    }

    /// Floats beside the copies under conjunctions only go with the first
    /// copy: two links per variable, not 2^(n+1) - 2.
    #[test]
    fn a_floating_quantifier_beside_conjunctions_goes_once() {
        let counts = |n: usize| {
            let vars: Vec<String> = (1..=n).map(|i| format!("X{i}")).collect();
            let body: Vec<String> = (1..=n).map(|i| format!("a{i}(X{i}) & b{i}(X{i})")).collect();
            let (mut st, problem) =
                problem(&[&format!("! [{}] : ({})", vars.join(","), body.join(" & "))], None);
            let ms = Settings { ms: true, ..Settings::default() };
            rewrite(&mut st, &problem, ms, &config()).expect("first-order").counts
        };
        assert_eq!(counts(3), Counts { changed: 1, fallback: 0, links: 6 });
        assert_eq!(counts(14), Counts { changed: 1, fallback: 0, links: 28 });
    }

    /// Of two floats in one disjunction, Z beside the copy of c goes with
    /// both copies, Y with the first only: the instance at the first gives
    /// the disjunction of the two, the one at the second gives c's part.
    #[test]
    fn a_shared_float_also_goes_with_the_first_copy() {
        let f = "! [X] : (a(X) & (((! [Y] : (q(Y) | (e(X) & $false))) & c(X)) | ! [Z] : (r(Z) | (e(X) & $false))))";
        let m = "(! [X] : a(X)) & (((! [Y] : q(Y)) & (! [X] : c(X))) | (! [Z] : r(Z)))";
        passes(&[f], None, &[(0, m)], 5);
        // without Z at the first copy, the check fails
        let (mut st, problem) = problem(&[f], None);
        let r = rewritten(&mut st, &problem, &[(0, m)]);
        let (before, after) = (problem.inputs[0].form, r.search[0]);
        assert!(certified(&st, before, &r.links, after, &config()));
        let without = [&r.links[..2], &r.links[3..]].concat();
        assert!(!certified(&st, before, &without, after, &config()));
    }

    /// A float beside one copy under a disjunction goes with that copy and
    /// the first, not with every copy: on 150 conjuncts the walk takes
    /// about 750 steps. (With every copy, 45151, for 10602 allowed.)
    #[test]
    fn a_float_goes_with_the_copies_it_shares_a_disjunction_with() {
        let body: Vec<String> = (1..=150).map(|i| format!("(a{i}(X) | ? [Z{i}] : q{i}(Z{i}))")).collect();
        let (mut st, problem) = problem(&[&format!("! [X] : ({})", body.join(" & "))], None);
        let ms = Settings { ms: true, ..Settings::default() };
        let counts = rewrite(&mut st, &problem, ms, &config()).expect("first-order").counts;
        assert_eq!(counts, Counts { changed: 1, fallback: 0, links: 150 });
    }

    /// F and M number their variables from the same base: two maps.
    #[test]
    fn the_two_sides_have_their_own_values() {
        let f = "! [A] : (p(A) & q(A) & ? [Y] : ! [Z] : ? [W] : (r(Y,Z,W) | s))";
        let m = "(! [A] : p(A)) & (! [A] : q(A)) & ((? [Y] : ! [Z] : ? [W] : r(Y,Z,W)) | s)";
        passes(&[f], None, &[(0, m)], 5);
    }

    /// `! [X1] : (a1(X1) & ! [X2] : (b1(X1) | (a2(X2) & ... an(Xn))))`:
    /// the quantifiers below each level float out of its two copies, and
    /// share a disjunction with one, so the walk goes down 2^n times.
    fn chain(n: usize) -> String {
        let mut f = format!("a{n}(X{n})");
        for i in (1..n).rev() {
            f = format!("a{i}(X{i}) & ! [X{}] : (b{i}(X{i}) | ({f}))", i + 1);
        }
        format!("! [X1] : ({f})")
    }

    /// A walk past its steps or past the deadline gives up, and so does
    /// the check of its links past the deadline: the input keeps its
    /// formula.
    #[test]
    fn a_long_walk_falls_back() {
        let counts = |n: usize, config: &Config| {
            let (mut st, problem) = problem(&[&chain(n)], None);
            let ms = Settings { ms: true, ..Settings::default() };
            rewrite(&mut st, &problem, ms, config).expect("first-order").counts
        };
        assert_eq!(counts(3, &config()), Counts { changed: 1, fallback: 0, links: 8 });
        assert_eq!(counts(14, &config()), Counts { changed: 1, fallback: 1, links: 0 });
        let late = Config { deadline: Some(Instant::now()), ..config() };
        assert_eq!(counts(3, &late), Counts { changed: 1, fallback: 1, links: 0 });
        // past the deadline, the check stops at its first link
        let (mut st, chain3) = problem(&[&chain(3)], None);
        let ms = Settings { ms: true, ..Settings::default() };
        let r = rewrite(&mut st, &chain3, ms, &config()).expect("first-order");
        let (before, after) = (chain3.inputs[0].form, r.search[0]);
        assert!(certified(&st, before, &r.links, after, &config()));
        assert!(!certified(&st, before, &r.links, after, &late));
        // and the walk at its first step, even where it makes no link
        let simp = Settings { simp: true, ..Settings::default() };
        for (c, fallback) in [(config(), 0), (late, 1)] {
            let (mut st, problem) = problem(&["(p | $false) & ! [X] : r(X)"], None);
            let counts = rewrite(&mut st, &problem, simp, &c).expect("first-order").counts;
            assert_eq!(counts, Counts { changed: 1, fallback, links: 0 });
        }
    }

    /// Each copy walks only the subformulas with a quantifier left to
    /// place: many copies of a quantifier over a large body fit the steps.
    /// (Walked whole per copy, these took 22651, 10201 and 18013 steps, for
    /// 10152, 10103 and 16005 allowed.)
    #[test]
    fn many_copies_fit_the_steps() {
        let counts = |f: &str| {
            let (mut st, problem) = problem(&[f], None);
            let ms = Settings { ms: true, ..Settings::default() };
            rewrite(&mut st, &problem, ms, &config()).expect("first-order").counts
        };
        let join = |n: usize, atom: &dyn Fn(usize) -> String, op: &str| {
            (1..=n).map(atom).collect::<Vec<_>>().join(op)
        };
        let dist = format!("! [X] : ({})", join(150, &|i| format!("a{i}(X)"), " & "));
        assert_eq!(counts(&dist), Counts { changed: 1, fallback: 0, links: 150 });
        let dist2 = format!("! [X,Y] : ({})", join(100, &|i| format!("a{i}(X,Y)"), " & "));
        assert_eq!(counts(&dist2), Counts { changed: 1, fallback: 0, links: 200 });
        let wide = |j: usize| format!("({})", join(2000, &|i| format!("q{j}_{i}(X)"), " | "));
        let wide = format!("! [X] : ({})", join(3, &wide, " & "));
        assert_eq!(counts(&wide), Counts { changed: 1, fallback: 0, links: 3 });
    }

    /// The link of each copy of a universal quantifier instantiates F's
    /// whole body: on n conjuncts, n links of size n + 1, for `LINK_SIZE`
    /// and the size of the statement, n + 2. Past it, the input keeps its
    /// formula, though the walk takes a single step. The link of each copy
    /// of an existential quantifier instantiates M's body only: on n
    /// disjuncts, n links of size 1.
    #[test]
    fn the_links_have_a_budget() {
        let counts = |n: usize, op: &str| {
            let body: Vec<String> = (1..=n).map(|i| format!("a{i}(X)")).collect();
            let q = if op == "&" { "!" } else { "?" };
            let (mut st, problem) = problem(&[&format!("{q} [X] : ({})", body.join(op))], None);
            let ms = Settings { ms: true, ..Settings::default() };
            rewrite(&mut st, &problem, ms, &config()).expect("first-order").counts
        };
        assert_eq!(counts(316, "&"), Counts { changed: 1, fallback: 0, links: 316 });
        assert_eq!(counts(317, "&"), Counts { changed: 1, fallback: 1, links: 0 });
        assert_eq!(counts(1000, "|"), Counts { changed: 1, fallback: 0, links: 1000 });
    }

    /// A rewriting that does not follow falls back to the input formula.
    #[test]
    fn a_wrong_rewriting_falls_back() {
        let (mut st, problem) = problem(&["? [X] : p(X)", "q"], None);
        let r = rewritten(&mut st, &problem, &[(0, "! [X] : p(X)"), (1, "q & q")]);
        assert_eq!(r.counts, Counts { changed: 2, fallback: 1, links: 0 });
        assert_eq!(r.search[0], problem.inputs[0].form);
        assert_ne!(r.search[1], problem.inputs[1].form);
        assert!(r.lift(&mut st).is_some());
        // a quantifier of M that comes from none of F
        let r = rewritten(&mut st, &problem, &[(1, "! [Y] : q")]);
        assert_eq!(r.counts, Counts { changed: 1, fallback: 1, links: 0 });
    }

    /// The rewritings of `simp`, as written by `show_formula`.
    #[test]
    fn simplification_drops_constants_and_merges_connectives() {
        let simp = |src: &str| {
            let mut changed = false;
            let f = simplify(formula(src), &mut changed);
            (crate::tptp::show_formula(&f), changed)
        };
        let same = |src: &str| {
            let (out, changed) = simp(src);
            assert!(!changed, "{src} gives {out}");
        };
        let gives = |src: &str, want: &str| {
            let want = crate::tptp::show_formula(&formula(want));
            assert_eq!(simp(src), (want, true), "{src}");
        };
        gives("! [X] : ((p(X) & $true) | $false)", "! [X] : p(X)");
        gives("~ ~ p", "p");
        gives("~ $true | q", "q");
        gives("p & (q & (r & s))", "p & q & r & s");
        gives("p | (q | $true)", "$true");
        gives("p & $false", "$false");
        gives("$false => p", "$true");
        gives("p => $false", "~ p");
        gives("~ p => $false", "p");
        gives("$true => p", "p");
        gives("p <=> $true", "p");
        gives("$false <=> ~ p", "p");
        gives("! [X] : ? [Y] : p(X)", "! [X] : p(X)");
        gives("! [X] : (p(X) | ~ $true)", "! [X] : p(X)");
        // nothing changes inside an operand of an equivalence
        same("(! [X] : (p(X) | $false)) <=> q");
        same("p & (q | r) & ~ s");
        same("! [X] : (p(X) => q(X))");
    }

    /// The formulas that `miniscope` gives, before the copies get names of
    /// their own; their walks are tested above.
    #[test]
    fn miniscoping_moves_quantifiers_inward() {
        let gives = |src: &str, want: &str| {
            let mut changed = false;
            let f = miniscope(formula(src), &mut changed);
            let want = crate::tptp::show_formula(&formula(want));
            assert_eq!((crate::tptp::show_formula(&f), changed), (want, true), "{src}");
        };
        gives("! [Y] : ? [X] : (p(X) | q(Y))", "(? [X] : p(X)) | (! [Y] : q(Y))");
        gives("? [X] : ! [Z] : (r(X,Z) | q)", "(? [X] : ! [Z] : r(X,Z)) | q");
        gives("? [X] : ! [Y] : (p(X) => p(Y))", "(! [X] : p(X)) => (! [Y] : p(Y))");
        gives("! [X] : (a(X) & ! [Y] : (b(X) | c(Y)))", "(! [X] : a(X)) & ((! [X] : b(X)) | (! [Y] : c(Y)))");
        gives(
            "! [A] : (p(A) & q(A) & ? [Y] : ! [Z] : ? [W] : (r(Y,Z,W) | s))",
            "(! [A] : p(A)) & (! [A] : q(A)) & ((? [Y] : ! [Z] : ? [W] : r(Y,Z,W)) | s)",
        );
        // exists over a conjunction, through a negation
        gives("? [X] : (p(X) & q(X) & r)", "(? [X] : (p(X) & q(X))) & r");
        gives("! [X] : ~ (p(X) & r)", "~ ((? [X] : p(X)) & r)");
        gives("! [X] : p", "p");
        let same = |src: &str| {
            let mut changed = false;
            let f = miniscope(formula(src), &mut changed);
            assert!(!changed, "{src} gives {}", crate::tptp::show_formula(&f));
        };
        // no quantifier moves past another, nor into an equivalence, nor
        // through a negation alone
        same("! [X] : ? [Y] : r(X,Y)");
        same("! [X] : (p(X) <=> q)");
        same("! [X] : ~ p(X)");
        same("! [X] : (p(X) => q(X))");
        same("! [X] : (p(X) | q(X))");
    }

    /// Which definitions keep one direction, and which.
    #[test]
    fn a_definition_used_in_one_polarity_keeps_one_direction() {
        let weakened = |forms: &[(&str, Role)]| {
            let statements: Vec<Statement> = forms.iter().map(|(f, r)| statement("s", *r, f)).collect();
            let shown = |f: Option<PForm>| f.map(|f| crate::tptp::show_formula(&f));
            one_way(&statements).into_iter().map(shown).collect::<Vec<_>>()
        };
        let show = |src: &str| Some(crate::tptp::show_formula(&formula(src)));
        let (ax, conj) = (Role::Axiom, Role::Conjecture);
        let d = "! [X] : (p(X) <=> ? [Y] : r(X,Y))";
        // only positive, only negative (in the conjecture), on the right
        let w = weakened(&[(d, ax), ("p(a)", ax)]);
        assert_eq!(w, [show("! [X] : (p(X) => ? [Y] : r(X,Y))"), None]);
        let w = weakened(&[(d, ax), ("p(a)", conj)]);
        assert_eq!(w, [show("! [X] : ((? [Y] : r(X,Y)) => p(X))"), None]);
        let w = weakened(&[("! [X] : ((? [Y] : r(X,Y)) <=> p(X))", ax), ("~ p(a)", ax)]);
        assert_eq!(w, [show("! [X] : ((? [Y] : r(X,Y)) => p(X))"), None]);
        // nowhere else
        assert_eq!(weakened(&[(d, ax)]), [show("! [X] : (p(X) => ? [Y] : r(X,Y))")]);
        // both polarities, under an equivalence, two definitions, p in F,
        // a conjecture, an argument that is no variable, a free variable
        assert_eq!(weakened(&[(d, ax), ("p(a) => p(b)", ax)]), [None, None]);
        assert_eq!(weakened(&[(d, ax), ("p(a) <=> q(b)", ax)]), [None, None]);
        assert_eq!(weakened(&[(d, ax), ("! [X] : (p(X) <=> s(X))", ax)]), [None, None]);
        assert_eq!(weakened(&[("! [X] : (p(X) <=> p(f(X)))", ax)]), [None]);
        assert_eq!(weakened(&[(d, conj)]), [None]);
        assert_eq!(weakened(&[("! [X] : (p(f(X)) <=> r(X,X))", ax)]), [None]);
        assert_eq!(weakened(&[("! [X,Y] : (p(X) <=> r(X,f(Y)))", ax)]), [None]);
        // the predicates of F are used under an equivalence: q keeps its
        // definition
        let w = weakened(&[("! [X] : (p(X) <=> q(X))", ax), ("! [X] : (q(X) <=> r(X,X))", ax)]);
        assert_eq!(w, [show("! [X] : (p(X) => q(X))"), None]);
    }

    /// Without a change, the search reads the input formulas.
    #[test]
    fn no_change_is_the_same_search() {
        let (mut st, problem) = problem(&["! [X] : ? [Y] : r(X,Y)", "p(a) | q"], Some("? [Z] : r(a,Z)"));
        let n = st.terms.len();
        let r = rewritten(&mut st, &problem, &[]);
        assert_eq!(r.counts, Counts::default());
        assert_eq!(r.search, problem.inputs.iter().map(|i| i.form).collect::<Vec<_>>());
        assert!(r.links.is_empty() && st.terms.len() == n);
        let lifted = r.lift(&mut st).unwrap();
        let same = problem.lift(&mut st).unwrap();
        assert!(lifted.iter().zip(&same).all(|(a, b)| a.lifted == b.lifted && a.gvars == b.gvars));
    }
}
