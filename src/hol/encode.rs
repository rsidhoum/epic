//! Higher-order formulas in first-order logic.
//!
//! - A symbol keeps as arguments those it has at every occurrence; what is
//!   applied further, or a variable, is applied by `apN(f, x)`, one symbol
//!   per type of `f`.
//! - A formula that is an argument is a term, and a term `t` of type `$o` is
//!   a formula as `holds(t)`. Connectives inside terms are functions, with
//!   axioms that say what they hold of.
//! - A lambda term `^ [x1..xn] : B` becomes `lamK(s1..sm)`, where `s1..sm`
//!   are the maximal subterms of `B` without variables bound in the lambda
//!   term: as an epsilon term becomes `epsK(s1..sm)`. Its axiom gives `B` as
//!   the value of `lamK(s1..sm)` at `x1..xn`.
//! - An equation between functions says that they agree everywhere, and one
//!   between formulas is an equivalence.
//! - A variable of type `$o` is true or false.

use super::elab::Hol;
use super::sorts::Sorts;
use super::term::{C, Defs, Norm, O, T, Tm, Ty};
use crate::tptp::{PForm, PTerm, Role, Statement, ThfStatement};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

/// The `file` of the axioms that the translation adds.
pub const DEFINITIONS: &str = "higher-order definitions";

/// The `file` of the extensionality axioms.
pub const EXTENSIONALITY: &str = "higher-order extensionality";

/// The `file` of the axioms of the lambda terms that the problem does not
/// have (see `templates`).
pub const TEMPLATES: &str = "higher-order templates";

/// A quantifier over `$o` is expanded up to this size of its body, and this
/// many times in a formula.
const BOOL_SIZE: u32 = 400;
const BOOL_TIMES: u32 = 64;

/// How a constant is written in first-order logic.
pub(super) struct Info {
    name: String,
    pub(super) ty: Ty,
    /// The arguments it has at every occurrence.
    pub(super) arity: usize,
    /// It occurs inside a term: not a predicate.
    pub(super) term: bool,
}

/// A lambda term: the types of its variables, its body over them and its
/// parameters.
pub(super) type Lam = (Vec<Ty>, Tm);

pub struct Encoder {
    pub(super) hol: Hol,
    taken: FxHashSet<String>,
    pub(super) info: FxHashMap<C, Info>,
    lams: FxHashMap<Lam, String>,
    /// The types of the variables to instantiate, and of those that stand
    /// for a value, in order of occurrence.
    pub(super) gamma: Vec<Ty>,
    pub(super) delta: Vec<Ty>,
    /// Lambda terms of equations, each in its scope.
    pub(super) named: Vec<(Tm, Vec<Ty>)>,
    ap: FxHashMap<Ty, String>,
    holds: String,
    sorts: Sorts,
    /// Axioms of constants and lambda terms: those still to be made.
    todo: Vec<Todo>,
    defined: FxHashSet<C>,
    out: Vec<(String, PForm)>,
    vars: u32,
    bools: u32,
}

enum Todo {
    Const(C),
    Lam { name: String, params: Vec<Ty>, lam: Lam },
}

type Env = Vec<(String, Ty)>;

/// The problem in first-order logic, with the sorts of its symbols.
pub fn encode(input: &[ThfStatement]) -> Result<(Vec<Statement>, Sorts), String> {
    let mut hol = Hol::new(input)?;
    let statements = std::mem::take(&mut hol.statements);
    let taken: FxHashSet<String> = hol.consts.iter().map(|c| c.name.clone()).collect();
    let mut me = Encoder {
        hol,
        taken,
        info: FxHashMap::default(),
        lams: FxHashMap::default(),
        gamma: Vec::new(),
        delta: Vec::new(),
        named: Vec::new(),
        ap: FxHashMap::default(),
        holds: String::new(),
        sorts: Sorts::default(),
        todo: Vec::new(),
        defined: FxHashSet::default(),
        out: Vec::new(),
        vars: 0,
        bools: 0,
    };
    me.holds = me.fresh("holds");
    me.sorts.preds.insert((me.holds.clone(), 1), vec![O]);
    me.sorts.holds = me.holds.clone();
    let mut prepared = Vec::new();
    for s in &statements {
        me.bools = 0;
        let pol = if s.role == Role::Conjecture { -1 } else { 1 };
        let f = me
            .solve_equations(&s.form)
            .and_then(|f| me.prepare(&f, pol, &mut Vec::new()))
            .ok_or("the normal form is too large (not supported)")?;
        me.scan_form(&f, &mut Vec::new());
        me.scan_vars(&f, pol);
        prepared.push(f);
    }
    let mut out = Vec::new();
    for (s, f) in statements.iter().zip(&prepared) {
        let form = me.form(f, &mut Vec::new());
        let src = &input[s.source];
        out.push(Statement {
            name: src.name.clone(),
            role: s.role,
            form,
            role_name: src.role_name.clone(),
            cnf: false,
            file: src.file.clone(),
            thf: Some(one_line(&src.text).into()),
            written: None,
        });
    }
    me.define();
    let definitions = me.out.len();
    me.extensionality();
    let extensionality = me.out.len();
    for (tys, ptys, body) in me.templates(&prepared) {
        me.add_template(tys, ptys, body);
    }
    let files: [Arc<str>; 3] = [DEFINITIONS.into(), EXTENSIONALITY.into(), TEMPLATES.into()];
    let axiom = |name, form, file: &Arc<str>| Statement {
        name,
        role: Role::Axiom,
        form,
        role_name: "axiom".into(),
        cnf: false,
        file: file.clone(),
        thf: None,
        written: None,
    };
    // the definitions come first, so that the conjecture stays last
    let names: FxHashSet<String> = out.iter().map(|s: &Statement| s.name.clone()).collect();
    let mut all: Vec<Statement> = me
        .out
        .drain(..)
        .enumerate()
        .map(|(i, (mut n, f))| {
            while names.contains(&n) {
                n.push('_');
            }
            axiom(n, f, &files[(i >= definitions) as usize + (i >= extensionality) as usize])
        })
        .collect();
    all.extend(out);
    Ok((all, me.sorts))
}

/// A formula without its comments and line breaks.
fn one_line(text: &str) -> String {
    let lines = text.lines().map(|l| if l.trim_start().starts_with('%') { "" } else { l });
    lines.flat_map(str::split_whitespace).collect::<Vec<_>>().join(" ")
}

fn not(f: PForm) -> PForm {
    match f {
        PForm::True => PForm::False,
        PForm::False => PForm::True,
        f => PForm::Not(Box::new(f)),
    }
}

fn junction(and: bool, xs: Vec<PForm>) -> PForm {
    let mut out = Vec::new();
    for x in xs {
        match (x, and) {
            (PForm::True, true) | (PForm::False, false) => {}
            (PForm::False, true) => return PForm::False,
            (PForm::True, false) => return PForm::True,
            (PForm::And(ys), true) | (PForm::Or(ys), false) => out.extend(ys),
            (x, _) => out.push(x),
        }
    }
    match out.len() {
        0 if and => PForm::True,
        0 => PForm::False,
        1 => out.pop().unwrap(),
        _ if and => PForm::And(out),
        _ => PForm::Or(out),
    }
}

fn imp(a: PForm, b: PForm) -> PForm {
    match (a, b) {
        (PForm::True, b) => b,
        (PForm::False, _) | (_, PForm::True) => PForm::True,
        (a, PForm::False) => not(a),
        (a, b) => PForm::Imp(Box::new(a), Box::new(b)),
    }
}

fn iff(a: PForm, b: PForm) -> PForm {
    match (a, b) {
        (PForm::True, x) | (x, PForm::True) => x,
        (PForm::False, x) | (x, PForm::False) => not(x),
        (a, b) => PForm::Iff(Box::new(a), Box::new(b)),
    }
}

fn quantified(all: bool, vars: Vec<String>, f: PForm) -> PForm {
    if vars.is_empty() {
        return f;
    }
    match f {
        PForm::True | PForm::False => f,
        f if all => PForm::Forall(vars, Box::new(f)),
        f => PForm::Exists(vars, Box::new(f)),
    }
}

impl Encoder {
    fn fresh(&mut self, base: &str) -> String {
        let mut name = base.to_string();
        while !self.taken.insert(name.clone()) {
            name.push('_');
        }
        name
    }

    fn fresh_var(&mut self, ty: Ty) -> String {
        self.vars += 1;
        let v = format!("X{}", self.vars);
        self.sorts.vars.insert(v.clone(), ty);
        v
    }

    pub(super) fn type_of(&mut self, t: &Tm, env: &mut Vec<Ty>) -> Ty {
        match t.t() {
            T::B(i) => env[env.len() - 1 - *i as usize],
            T::C(c) => self.hol.const_ty(*c),
            T::A(f, _) => {
                let tf = self.type_of(f, env);
                self.hol.types.split(tf).expect("well-typed").1
            }
            T::L(a, b) => {
                env.push(*a);
                let tb = self.type_of(b, env);
                env.pop();
                self.hol.types.fun(*a, tb)
            }
        }
    }

    fn is_fun(&self, t: Ty) -> bool {
        self.hol.types.split(t).is_some()
    }

    pub(super) fn nf(&self, t: &Tm) -> Option<Tm> {
        Norm { defs: &Defs::default(), fuel: 10_000_000 }.nf(t)
    }

    // ---- before the translation

    /// The formula with its equations between functions and its
    /// quantifiers over `$o` replaced by what they mean. `pol`: 1 asserted,
    /// -1 denied, 0 both.
    fn prepare(&mut self, t: &Tm, pol: i8, env: &mut Vec<Ty>) -> Option<Tm> {
        let (h, args) = t.spine();
        let T::C(c) = h.t() else { return self.prepare_term(t, env) };
        Some(match (*c, &args[..]) {
            (C::Not, [a]) => Tm::op(C::Not, [self.prepare(a, -pol, env)?]),
            (C::And | C::Or, [a, b]) => Tm::op(*c, [self.prepare(a, pol, env)?, self.prepare(b, pol, env)?]),
            (C::Imp, [a, b]) => Tm::op(*c, [self.prepare(a, -pol, env)?, self.prepare(b, pol, env)?]),
            (C::Iff, [a, b]) => Tm::op(*c, [self.prepare(a, 0, env)?, self.prepare(b, 0, env)?]),
            (C::Eq(ty), [s, t]) if self.is_fun(ty) => {
                let (tys, res) = self.hol.types.args(ty);
                let n = tys.len() as u32;
                let depth = env.len();
                env.extend(&tys);
                let mut side = |me: &mut Self, s: &Tm| {
                    let x = Tm::apps(s.shift(n as i32, 0), (0..n).rev().map(Tm::b));
                    let x = me.nf(&x)?;
                    if res == O { me.prepare(&x, 0, env) } else { me.prepare_term(&x, env) }
                };
                let (a, b) = (side(self, s)?, side(self, t)?);
                env.truncate(depth);
                let mut f = Tm::op(if res == O { C::Iff } else { C::Eq(res) }, [a, b]);
                for &a in tys.iter().rev() {
                    f = Tm::op(C::All(a), [Tm::lam(a, f)]);
                }
                let lambda = |t: &Tm| matches!(t.t(), T::L(..));
                let plain = |t: &Tm| !lambda(t) && (res != O || !matches!(t.t(), T::B(_)));
                for t in [s, t].into_iter().filter(|t| lambda(t)) {
                    let t = self.prepare_term(t, env)?;
                    self.named.push((t, env.clone()));
                }
                if pol > 0 && plain(s) && plain(t) {
                    let (s, t) = (self.prepare_term(s, env)?, self.prepare_term(t, env)?);
                    f = Tm::op(C::And, [Tm::op(C::Eq(ty), [s, t]), f]);
                }
                f
            }
            (C::All(ty) | C::Ex(ty), [f]) => {
                let body = match f.t() {
                    T::L(_, b) => b.clone(),
                    _ => Tm::app(f.shift(1, 0), Tm::b(0)),
                };
                let all = matches!(c, C::All(_));
                // as an argument, `true` and `false` are no other terms
                let (argument, gamma) = (argument(&body, 0), pol == if all { 1 } else { -1 });
                let split =
                    ty == O && body.size() <= BOOL_SIZE && self.bools < BOOL_TIMES && (!argument || gamma);
                let mut parts = Vec::new();
                if split {
                    self.bools += 1;
                    for v in [C::True, C::False] {
                        let b = self.nf(&body.subst(&Tm::c(v)))?;
                        parts.push(self.prepare(&b, pol, env)?);
                    }
                }
                if !split || argument {
                    env.push(ty);
                    let b = self.prepare(&body, pol, env);
                    env.pop();
                    parts.push(Tm::op(*c, [Tm::lam(ty, b?)]));
                }
                let op = if all { C::And } else { C::Or };
                parts.into_iter().reduce(|a, b| Tm::op(op, [a, b])).expect("not empty")
            }
            _ => self.prepare_term(t, env)?,
        })
    }

    /// The formula with `? [X] : ( X = t & A )` replaced by `A` at `t`, and
    /// `! [X] : ( X = t => A )` too.
    fn solve_equations(&mut self, t: &Tm) -> Option<Tm> {
        let (h, args) = t.spine();
        match (h.t(), &args[..]) {
            (T::C(C::Not | C::And | C::Or | C::Imp | C::Iff), _) => {
                let args: Option<Vec<Tm>> = args.iter().map(|a| self.solve_equations(a)).collect();
                Some(Tm::apps(h, args?))
            }
            (T::C(c @ (C::All(ty) | C::Ex(ty))), [f]) => {
                let T::L(_, b) = f.t() else { return Some(t.clone()) };
                let b = self.solve_equations(b)?;
                let all = matches!(c, C::All(_));
                let mut binders = Vec::new();
                let mut parts = Vec::new();
                conjuncts(&b, all, &mut binders, &mut parts);
                let k = binders.len() as u32;
                let solved = parts.iter().enumerate().find_map(|(i, (p, n))| {
                    let (h, args) = p.spine();
                    let (T::C(C::Eq(_)), [l, r]) = (h.t(), &args[..]) else { return None };
                    // seen under the binders so far
                    let is_x = |t: &Tm| *t.t() == T::B(*n);
                    let u = if is_x(l) && !r.has_var(*n) {
                        r
                    } else if is_x(r) && !l.has_var(*n) {
                        l
                    } else {
                        return None;
                    };
                    Some((i, u.shift((k - n) as i32, 0)))
                });
                let Some((i, u)) = solved else { return Some(Tm::op(*c, [Tm::lam(*ty, b)])) };
                let mut body = Tm::c(C::True);
                for (j, (p, n)) in parts.iter().enumerate().rev() {
                    if i != j {
                        let p = eliminate(&p.shift((k - n) as i32, 0), k, &u);
                        body = if *body.t() == T::C(C::True) { p } else { Tm::op(C::And, [p, body]) };
                    }
                }
                for ty in binders.iter().rev() {
                    body = Tm::op(C::Ex(*ty), [Tm::lam(*ty, body)]);
                }
                if all {
                    body = Tm::op(C::Not, [body]);
                }
                let body = self.nf(&body)?;
                if body.size() as u64 > 4 * b.size() as u64 + 200 {
                    return Some(Tm::op(*c, [Tm::lam(*ty, b)]));
                }
                self.solve_equations(&body)
            }
            _ => Some(t.clone()),
        }
    }

    fn prepare_term(&mut self, t: &Tm, env: &mut Vec<Ty>) -> Option<Tm> {
        if let T::L(a, b) = t.t() {
            env.push(*a);
            let is_form = self.type_of(b, env) == O;
            let b = if is_form { self.prepare(b, 0, env) } else { self.prepare_term(b, env) };
            env.pop();
            return Some(Tm::lam(*a, b?));
        }
        let (h, args) = t.spine();
        let mut out = h;
        for x in args {
            out = Tm::app(out, self.prepare_term(&x, env)?);
        }
        Some(out)
    }

    /// Notes how many arguments each constant has in a formula.
    fn scan_form(&mut self, t: &Tm, env: &mut Vec<Ty>) {
        let (h, args) = t.spine();
        match (h.t(), &args[..]) {
            (T::C(C::Not), [_]) | (T::C(C::And | C::Or | C::Imp | C::Iff), [_, _]) => {
                args.iter().for_each(|a| self.scan_form(a, env));
            }
            (T::C(C::All(ty) | C::Ex(ty)), [f]) => {
                let T::L(_, b) = f.t() else { unreachable!("prepared") };
                env.push(*ty);
                self.scan_form(b, env);
                env.pop();
            }
            (T::C(C::True | C::False), []) => {}
            (T::C(C::Eq(_)), [_, _]) => args.iter().for_each(|a| self.scan_term(a, env)),
            (hd, _) => {
                if let T::C(c) = hd {
                    self.note(*c, args.len(), false);
                }
                args.iter().for_each(|a| self.scan_term(a, env));
            }
        }
    }

    fn scan_term(&mut self, t: &Tm, env: &mut Vec<Ty>) {
        if let T::L(a, b) = t.t() {
            env.push(*a);
            if self.type_of(b, env) == O {
                self.scan_form(b, env);
            } else {
                self.scan_term(b, env);
            }
            env.pop();
            return;
        }
        let (h, args) = t.spine();
        if let T::C(c) = h.t() {
            self.note(*c, args.len(), true);
        }
        args.iter().for_each(|a| self.scan_term(a, env));
    }

    pub(super) fn note(&mut self, c: C, n: usize, term: bool) {
        // choice is a term even where it heads a formula
        let term = term || matches!(c, C::Choice(_));
        if let Some(i) = self.info.get_mut(&c) {
            i.arity = i.arity.min(n);
            i.term |= term;
            return;
        }
        let ty = self.hol.const_ty(c);
        let name = match c {
            C::User(k) => self.hol.consts[k as usize].name.clone(),
            C::True => self.fresh("true"),
            C::False => self.fresh("false"),
            C::Not => self.fresh("not"),
            C::And => self.fresh("and"),
            C::Or => self.fresh("or"),
            C::Imp => self.fresh("implies"),
            C::Iff => self.fresh("iff"),
            C::Eq(a) => self.fresh(&format!("equal{a}")),
            C::All(a) => self.fresh(&format!("all{a}")),
            C::Ex(a) => self.fresh(&format!("some{a}")),
            C::Choice(a) => self.fresh(&format!("choice{a}")),
            C::Param(_) => unreachable!("only inside a lambda term being lifted"),
        };
        self.info.insert(c, Info { name, ty, arity: n, term });
    }

    // ---- the translation

    fn holds(&mut self, t: PTerm) -> PForm {
        PForm::Atom(self.holds.clone(), vec![t])
    }

    fn form(&mut self, t: &Tm, env: &mut Env) -> PForm {
        let (h, args) = t.spine();
        match (h.t(), &args[..]) {
            (T::C(C::True), []) => PForm::True,
            (T::C(C::False), []) => PForm::False,
            (T::C(C::Not), [a]) => not(self.form(a, env)),
            (T::C(c @ (C::And | C::Or)), [a, b]) => {
                let xs = vec![self.form(a, env), self.form(b, env)];
                junction(*c == C::And, xs)
            }
            (T::C(C::Imp), [a, b]) => imp(self.form(a, env), self.form(b, env)),
            (T::C(C::Iff), [a, b]) => iff(self.form(a, env), self.form(b, env)),
            (T::C(C::Eq(_)), [a, b]) => PForm::Eq(self.term(a, env), self.term(b, env)),
            (T::C(c @ (C::All(_) | C::Ex(_))), [_]) => {
                let all = matches!(c, C::All(_));
                let depth = env.len();
                let mut vars = Vec::new();
                let mut t = t.clone();
                while let Some((ty, b)) = quantifier(&t, all) {
                    let v = self.fresh_var(ty);
                    vars.push(v.clone());
                    env.push((v, ty));
                    t = b;
                }
                let b = self.form(&t, env);
                env.truncate(depth);
                quantified(all, vars, b)
            }
            (T::C(c), _) if !self.info[c].term => {
                let name = self.info[c].name.clone();
                let args: Vec<PTerm> = args.iter().map(|a| self.term(a, env)).collect();
                let sorts = self.hol.types.args(self.info[c].ty).0;
                self.sorts.preds.insert((name.clone(), args.len()), sorts);
                PForm::Atom(name, args)
            }
            _ => {
                let t = self.term(t, env);
                self.holds(t)
            }
        }
    }

    fn term(&mut self, t: &Tm, env: &mut Env) -> PTerm {
        let (h, args) = t.spine();
        match h.t() {
            T::L(..) => {
                debug_assert!(args.is_empty(), "normal");
                self.lift(t, env)
            }
            T::B(i) => {
                let (v, ty) = env[env.len() - 1 - *i as usize].clone();
                self.apply(PTerm::Var(v), ty, &args, env)
            }
            T::C(c) => self.constant(*c, &args, env),
            T::A(..) => unreachable!("the head of a spine"),
        }
    }

    /// The constant `c` applied to `args`.
    fn constant(&mut self, c: C, args: &[Tm], env: &mut Env) -> PTerm {
        if !matches!(c, C::User(_)) && self.defined.insert(c) {
            self.todo.push(Todo::Const(c));
        }
        let Info { name, ty, arity, .. } = &self.info[&c];
        let (name, ty, n) = (name.clone(), *ty, *arity);
        let (tys, _) = self.hol.types.args(ty);
        let res = self.hol.types.funs(&tys[n..], self.hol.types.args(ty).1);
        self.sorts.funs.insert((name.clone(), n), (tys[..n].to_vec(), res));
        let first: Vec<PTerm> = args[..n].iter().map(|a| self.term(a, env)).collect();
        self.apply(PTerm::App(name, first), res, &args[n..], env)
    }

    /// `f`, of type `ty`, applied to `args`.
    fn apply(&mut self, f: PTerm, ty: Ty, args: &[Tm], env: &mut Env) -> PTerm {
        let (mut f, mut ty) = (f, ty);
        for a in args {
            let x = self.term(a, env);
            (f, ty) = self.ap(f, ty, x);
        }
        f
    }

    fn ap(&mut self, f: PTerm, ty: Ty, x: PTerm) -> (PTerm, Ty) {
        let (a, b) = self.hol.types.split(ty).expect("well-typed");
        let name = match self.ap.get(&ty) {
            Some(n) => n.clone(),
            None => {
                let n = self.fresh(&format!("ap{ty}"));
                self.ap.insert(ty, n.clone());
                self.sorts.aps.insert(n.clone());
                self.sorts.funs.insert((n.clone(), 2), (vec![ty, a], b));
                n
            }
        };
        (PTerm::App(name, vec![f, x]), b)
    }

    /// The lambda term `t` in the scope `types`, its maximal subterms without
    /// its variables as parameters; those, and their types.
    pub(super) fn shape(&mut self, t: &Tm, types: &mut Vec<Ty>) -> (Lam, Vec<Tm>, Vec<Ty>) {
        let depth = types.len();
        let mut tys = Vec::new();
        let mut b = t.clone();
        while let T::L(a, c) = b.t() {
            tys.push(*a);
            let c = c.clone();
            b = c;
        }
        types.extend(&tys);
        let res = self.type_of(&b, types);
        let mut params: Vec<Tm> = Vec::new();
        let body = self.abstracted(&b, tys.len() as u32, res == O, types, &mut params);
        types.truncate(depth);
        let ptys: Vec<Ty> = params.iter().map(|p| self.type_of(p, types)).collect();
        ((tys, body), params, ptys)
    }

    /// The lambda term `t`, as `lamK` of its parameters.
    fn lift(&mut self, t: &Tm, env: &mut Env) -> PTerm {
        let mut types: Vec<Ty> = env.iter().map(|e| e.1).collect();
        let (lam, params, ptys) = self.shape(t, &mut types);
        let ty = self.type_of(t, &mut types);
        let args: Vec<PTerm> = params.iter().map(|p| self.term(p, env)).collect();
        let name = match self.lams.get(&lam) {
            Some(n) => n.clone(),
            None => {
                let k = self.lams.len();
                let name = self.fresh(&format!("lam{k}"));
                self.lams.insert(lam.clone(), name.clone());
                self.sorts.funs.insert((name.clone(), params.len()), (ptys.clone(), ty));
                self.todo.push(Todo::Lam { name: name.clone(), params: ptys, lam });
                name
            }
        };
        PTerm::App(name, args)
    }

    /// `t`, under `d` binders of a lambda term, with its maximal subterms
    /// without variables of those replaced by parameters.
    fn abstracted(&mut self, t: &Tm, d: u32, form: bool, types: &mut Vec<Ty>, params: &mut Vec<Tm>) -> Tm {
        let param = |t: &Tm, params: &mut Vec<Tm>| {
            let t = t.shift(-(d as i32), d);
            let k = params.iter().position(|p| *p == t).unwrap_or_else(|| {
                params.push(t);
                params.len() - 1
            });
            Tm::c(C::Param(k as u32))
        };
        if !form && t.free_of(d) {
            return param(t, params);
        }
        if let T::L(a, b) = t.t() {
            types.push(*a);
            let is_form = self.type_of(b, types) == O;
            let b = self.abstracted(b, d + 1, is_form, types, params);
            types.pop();
            return Tm::lam(*a, b);
        }
        let (h, args) = t.spine();
        let (in_form, head) = match h.t() {
            T::B(i) if *i >= d => (false, param(&h, params)),
            T::C(C::Not | C::And | C::Or | C::Imp | C::Iff) => (form, h),
            T::C(C::All(_) | C::Ex(_)) if form => {
                // under the binder, a formula
                (false, h)
            }
            _ => (false, h),
        };
        let mut out = head;
        for x in &args {
            let x = match x.t() {
                // the binder of a quantifier stays with it
                T::L(a, b) if form && matches!(out.t(), T::C(C::All(_) | C::Ex(_))) => {
                    types.push(*a);
                    let b = self.abstracted(b, d + 1, true, types, params);
                    types.pop();
                    Tm::lam(*a, b)
                }
                _ => self.abstracted(x, d, in_form, types, params),
            };
            out = Tm::app(out, x);
        }
        out
    }

    /// Notes the types of the quantified variables of a formula.
    fn scan_vars(&mut self, t: &Tm, pol: i8) {
        let (h, args) = t.spine();
        match (h.t(), &args[..]) {
            (T::C(C::Not), [a]) => self.scan_vars(a, -pol),
            (T::C(C::And | C::Or), [a, b]) => {
                self.scan_vars(a, pol);
                self.scan_vars(b, pol);
            }
            (T::C(C::Imp), [a, b]) => {
                self.scan_vars(a, -pol);
                self.scan_vars(b, pol);
            }
            (T::C(C::Iff), [a, b]) => {
                self.scan_vars(a, 0);
                self.scan_vars(b, 0);
            }
            (T::C(c @ (C::All(ty) | C::Ex(ty))), [f]) => {
                let sign = if matches!(c, C::All(_)) { 1 } else { -1 };
                if pol != -sign && !self.gamma.contains(ty) {
                    self.gamma.push(*ty);
                }
                if pol != sign && !self.delta.contains(ty) {
                    self.delta.push(*ty);
                }
                if let T::L(_, b) = f.t() {
                    self.scan_vars(b, pol);
                }
            }
            _ => args.iter().for_each(|a| self.scan_lambdas(a)),
        }
    }

    fn scan_lambdas(&mut self, t: &Tm) {
        match t.t() {
            T::A(f, x) => {
                self.scan_lambdas(f);
                self.scan_lambdas(x);
            }
            T::L(_, b) => self.scan_vars(b, 0),
            T::B(_) | T::C(_) => {}
        }
    }

    // ---- the axioms of constants and lambda terms

    fn define(&mut self) {
        while let Some(t) = self.todo.pop() {
            match t {
                Todo::Const(c) => self.define_const(c),
                Todo::Lam { name, params, lam } => self.define_lam(&name, &params, &lam),
            }
        }
    }

    /// The axiom of a lambda term that the problem does not have.
    fn add_template(&mut self, tys: Vec<Ty>, ptys: Vec<Ty>, body: Tm) {
        let lam = (tys, body);
        if self.lams.contains_key(&lam) {
            return;
        }
        let name = self.fresh(&format!("lam{}", self.lams.len()));
        self.lams.insert(lam.clone(), name.clone());
        let mut types: Vec<Ty> = ptys.iter().chain(&lam.0).copied().collect();
        let body = params_to_vars(&lam.1, ptys.len() as u32, lam.0.len() as u32, 0);
        let res = self.type_of(&body, &mut types);
        let ty = self.hol.types.funs(&lam.0, res);
        self.sorts.funs.insert((name.clone(), ptys.len()), (ptys.clone(), ty));
        self.define_lam(&name, &ptys, &lam);
        self.define();
    }

    fn define_lam(&mut self, name: &str, ptys: &[Ty], (tys, body): &Lam) {
        let mut env: Env = Vec::new();
        for &ty in ptys.iter().chain(tys) {
            let v = self.fresh_var(ty);
            env.push((v, ty));
        }
        let vars: Vec<String> = env.iter().map(|e| e.0.clone()).collect();
        let (np, n) = (ptys.len(), tys.len());
        let body = params_to_vars(body, np as u32, n as u32, 0);
        let mut types: Vec<Ty> = env.iter().map(|e| e.1).collect();
        let res = self.type_of(&body, &mut types);
        let mut ty = self.hol.types.funs(tys, res);
        let mut lhs = PTerm::App(name.into(), vars[..np].iter().map(|v| PTerm::Var(v.clone())).collect());
        for v in &vars[np..] {
            (lhs, ty) = self.ap(lhs, ty, PTerm::Var(v.clone()));
        }
        let f = if ty == O {
            let b = self.form(&body, &mut env);
            let l = self.holds(lhs);
            iff(l, b)
        } else {
            PForm::Eq(lhs, self.term(&body, &mut env))
        };
        self.out.push((format!("{name}_def"), quantified(true, vars, f)));
    }

    fn define_const(&mut self, c: C) {
        let Info { name, ty, arity, .. } = &self.info[&c];
        let (name, ty, n) = (name.clone(), *ty, *arity);
        let (tys, res) = self.hol.types.args(ty);
        let vars: Vec<String> = tys.iter().map(|&t| self.fresh_var(t)).collect();
        let v: Vec<PTerm> = vars.iter().map(|v| PTerm::Var(v.clone())).collect();
        let mut t = PTerm::App(name.clone(), v[..n].to_vec());
        let mut rest = self.hol.types.funs(&tys[n..], res);
        for x in &v[n..] {
            (t, rest) = self.ap(t, rest, x.clone());
        }
        let f = match c {
            C::Choice(a) => {
                // ! [P,X] : ( P X => P (choice P) )
                let x = self.fresh_var(a);
                let p = self.hol.types.fun(a, O);
                let mut t = PTerm::App(name.clone(), v[..n.min(1)].to_vec());
                if n == 0 {
                    (t, _) = self.ap(t, ty, v[0].clone());
                }
                let (l, _) = self.ap(v[0].clone(), p, PTerm::Var(x.clone()));
                let (r, _) = self.ap(v[0].clone(), p, t);
                let f = imp(self.holds(l), self.holds(r));
                quantified(true, vec![vars[0].clone(), x], f)
            }
            _ => {
                let l = self.holds(t);
                let h = |k: usize| PForm::Atom(self.holds.clone(), vec![v[k].clone()]);
                let r = match c {
                    C::True => PForm::True,
                    C::False => PForm::False,
                    C::Not => not(h(0)),
                    C::And => junction(true, vec![h(0), h(1)]),
                    C::Or => junction(false, vec![h(0), h(1)]),
                    C::Imp => imp(h(0), h(1)),
                    C::Iff => iff(h(0), h(1)),
                    C::Eq(a) => self.agree(v[0].clone(), v[1].clone(), a),
                    C::All(a) | C::Ex(a) => {
                        let x = self.fresh_var(a);
                        let p = self.hol.types.fun(a, O);
                        let (b, _) = self.ap(v[0].clone(), p, PTerm::Var(x.clone()));
                        let b = self.holds(b);
                        quantified(matches!(c, C::All(_)), vec![x], b)
                    }
                    C::User(_) | C::Choice(_) | C::Param(_) => unreachable!("has no definition"),
                };
                quantified(true, vars, iff(l, r))
            }
        };
        self.out.push((format!("{name}_def"), f));
    }

    /// Extensionality, where it matters: a symbol with an argument that is a
    /// function or a formula has the same value at functions that agree
    /// everywhere, and at equivalent formulas. (Stated of the arguments
    /// alone, `f = g` would be used at terms of any type.)
    fn extensionality(&mut self) {
        let logical: FxHashSet<String> = self
            .info
            .iter()
            .filter(|(c, _)| !matches!(c, C::User(_) | C::Choice(_)))
            .map(|x| x.1.name.clone())
            .collect();
        let lams: FxHashSet<&String> = self.lams.values().collect();
        // the symbol, the types of its arguments, the type of its value (as
        // a predicate, none)
        let mut symbols: Vec<(String, Vec<Ty>, Option<Ty>)> = Vec::new();
        for ((name, _), (args, res)) in &self.sorts.funs {
            if !logical.contains(name) && !lams.contains(name) {
                symbols.push((name.clone(), args.clone(), Some(*res)));
            }
        }
        for ((name, _), args) in &self.sorts.preds {
            if *name != self.holds {
                symbols.push((name.clone(), args.clone(), None));
            }
        }
        symbols.sort();
        for (name, args, res) in symbols {
            for i in 0..args.len() {
                let applied = i == 0 && self.sorts.aps.contains(&name);
                if applied || args[i] != O && !self.is_fun(args[i]) {
                    continue;
                }
                let mut vars: Vec<String> = args.iter().map(|&t| self.fresh_var(t)).collect();
                let other = self.fresh_var(args[i]);
                let same = self.agree(PTerm::Var(vars[i].clone()), PTerm::Var(other.clone()), args[i]);
                let mut at: Vec<PTerm> = vars.iter().map(|v| PTerm::Var(v.clone())).collect();
                let l = at.clone();
                at[i] = PTerm::Var(other.clone());
                let value = match res {
                    None => iff(PForm::Atom(name.clone(), l), PForm::Atom(name.clone(), at)),
                    Some(res) => {
                        let (l, r) = (PTerm::App(name.clone(), l), PTerm::App(name.clone(), at));
                        if res == O { iff(self.holds(l), self.holds(r)) } else { PForm::Eq(l, r) }
                    }
                };
                vars.push(other);
                self.out.push((format!("{name}_ext{i}"), quantified(true, vars, imp(same, value))));
            }
        }
    }

    /// `f` and `g`, of type `ty`, agree everywhere.
    fn agree(&mut self, f: PTerm, g: PTerm, ty: Ty) -> PForm {
        let (tys, res) = self.hol.types.args(ty);
        let vars: Vec<String> = tys.iter().map(|&t| self.fresh_var(t)).collect();
        let (mut f, mut g, mut ty) = (f, g, ty);
        for v in &vars {
            let (a, next) = self.ap(f, ty, PTerm::Var(v.clone()));
            (g, _) = self.ap(g, ty, PTerm::Var(v.clone()));
            (f, ty) = (a, next);
        }
        let eq = if res == O { iff(self.holds(f), self.holds(g)) } else { PForm::Eq(f, g) };
        quantified(true, vars, eq)
    }
}

/// Does the variable `i` levels up occur in the formula `t` as an argument?
fn argument(t: &Tm, i: u32) -> bool {
    let (h, args) = t.spine();
    match (h.t(), &args[..]) {
        (T::C(C::Not | C::And | C::Or | C::Imp | C::Iff), _) => args.iter().any(|a| argument(a, i)),
        (T::C(C::All(_) | C::Ex(_)), [f]) => match f.t() {
            T::L(_, b) => argument(b, i + 1),
            _ => f.has_var(i),
        },
        _ => args.iter().any(|a| a.has_var(i)),
    }
}

/// The conjuncts of a formula (of its negation, if `neg`), the existential
/// quantifiers among them moved outside: their types go to `binders`, and
/// each conjunct to `out` with the number of them that it is under.
fn conjuncts(t: &Tm, neg: bool, binders: &mut Vec<Ty>, out: &mut Vec<(Tm, u32)>) {
    fn go(t: &Tm, seen: u32, neg: bool, binders: &mut Vec<Ty>, out: &mut Vec<(Tm, u32)>) {
        // `t` is under the first `seen` binders
        let (h, args) = t.spine();
        match (h.t(), &args[..], neg) {
            (T::C(C::Not), [a], _) => go(a, seen, !neg, binders, out),
            (T::C(C::And), [a, b], false) | (T::C(C::Or), [a, b], true) => {
                go(a, seen, neg, binders, out);
                go(b, seen, neg, binders, out);
            }
            (T::C(C::Imp), [a, b], true) => {
                go(a, seen, false, binders, out);
                go(b, seen, true, binders, out);
            }
            (T::C(C::Ex(ty)), [f], false) | (T::C(C::All(ty)), [f], true) if matches!(f.t(), T::L(..)) => {
                let T::L(_, b) = f.t() else { unreachable!() };
                // the new binder goes inside those met since `seen`
                let d = binders.len() as u32 - seen;
                binders.push(*ty);
                go(&b.shift(d as i32, 1), binders.len() as u32, neg, binders, out);
            }
            _ => out.push((if neg { Tm::op(C::Not, [t.clone()]) } else { t.clone() }, seen)),
        }
    }
    go(t, 0, neg, binders, out);
}

/// `t` with `u` for the variable `k` levels up, which goes (and is not in
/// `u`).
fn eliminate(t: &Tm, k: u32, u: &Tm) -> Tm {
    fn go(t: &Tm, k: u32, u: &Tm, d: u32) -> Tm {
        match t.t() {
            T::B(i) if *i == k + d => u.shift(d as i32, 0),
            T::B(i) if *i > k + d => Tm::b(i - 1),
            T::B(_) | T::C(_) => t.clone(),
            T::A(f, x) => Tm::app(go(f, k, u, d), go(x, k, u, d)),
            T::L(ty, b) => Tm::lam(*ty, go(b, k, u, d + 1)),
        }
    }
    let u = u.shift(-1, k);
    go(t, k, &u, 0)
}

/// The type and the body of a quantifier that heads `t`.
fn quantifier(t: &Tm, all: bool) -> Option<(Ty, Tm)> {
    let T::A(q, f) = t.t() else { return None };
    match (q.t(), f.t()) {
        (T::C(C::All(_)), T::L(ty, b)) if all => Some((*ty, b.clone())),
        (T::C(C::Ex(_)), T::L(ty, b)) if !all => Some((*ty, b.clone())),
        _ => None,
    }
}

/// The body of a lambda term of `n` variables and `np` parameters, under
/// `d` more binders, with its parameters as variables bound outside.
fn params_to_vars(t: &Tm, np: u32, n: u32, d: u32) -> Tm {
    match t.t() {
        T::C(C::Param(k)) => Tm::b(d + n + (np - 1 - k)),
        T::B(_) | T::C(_) => t.clone(),
        T::A(f, x) => Tm::app(params_to_vars(f, np, n, d), params_to_vars(x, np, n, d)),
        T::L(ty, b) => Tm::lam(*ty, params_to_vars(b, np, n, d + 1)),
    }
}
