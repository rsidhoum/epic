//! Lambda terms to try as witnesses, beyond those of the problem.
//!
//! First-order unification finds a witness of a function type among the
//! terms there are. So that there are some, each type of a variable to
//! instantiate gets the lambda terms of a few shapes, over parameters that
//! unification fills in (`Y`, `H`):
//!
//! - always true, always false;
//! - `^ [X] : ~ (H @ X)`, and the conjunction and disjunction of two;
//! - `^ [X1,X2] : X1 = Y`, `^ [X1,X2] : X1 = X2`;
//! - a symbol of the problem, or a parameter, whose arguments are variables
//!   or parameters: `^ [X] : p @ X @ Y`;
//! - a variable applied likewise, `^ [X] : X @ Y`, and one by itself.
//!
//! Before those, the lambda terms that the formulas of the problem suggest:
//!
//! - the sides of equations between functions;
//! - from `! [X] : A` and `? [X] : A`, `^ [X] : A`;
//! - from an atom or a term, `^ [X] : A` where `X` replaces a subterm;
//! - from `? [Y] : A`, where `X` is bound outside, `^ [X] : @+ [Y] : A`.

use super::encode::Encoder;
use super::term::{C, O, T, Tm, Ty};
use rustc_hash::{FxHashMap, FxHashSet};

/// The most templates in all, for one type, and for one head at a type.
const MAX_ALL: usize = 120;
const MAX_TYPE: usize = 40;
const MAX_HEAD: usize = 6;

/// The most that the formulas suggest, in all and for one type, and the
/// largest.
const MAX_FOUND: usize = 60;
const MAX_FOUND_TYPE: usize = 20;
const MAX_FOUND_SIZE: u32 = 60;

/// The most subterms of an atom of one type that a variable replaces.
const MAX_SUBTERMS: usize = 4;

/// The types of the variables and of the parameters, and the body.
type Template = (Vec<Ty>, Vec<Ty>, Tm);

/// A template being made.
struct Making {
    tys: Vec<Ty>,
    ptys: Vec<Ty>,
}

impl Making {
    /// The variable number `i`.
    fn var(&self, i: usize) -> Tm {
        Tm::b((self.tys.len() - 1 - i) as u32)
    }

    fn param(&mut self, ty: Ty) -> Tm {
        self.ptys.push(ty);
        Tm::c(C::Param(self.ptys.len() as u32 - 1))
    }

    /// `h` at all the variables.
    fn at_vars(&self, h: Tm) -> Tm {
        Tm::apps(h, (0..self.tys.len()).map(|i| self.var(i)))
    }
}

/// What heads the body of a template.
#[derive(Clone, Copy)]
enum Head {
    Const(C),
    Param,
    Var(usize),
}

impl Encoder {
    /// The templates, for the formulas `forms`.
    pub(super) fn templates(&mut self, forms: &[Tm]) -> Vec<Template> {
        let mut out: Vec<Template> = self.found(forms);
        let max = out.len() + MAX_ALL;
        let gamma: Vec<Ty> =
            self.gamma.iter().copied().filter(|&t| self.hol.types.split(t).is_some()).collect();
        // symbols in order of declaration
        let mut consts: Vec<u32> =
            self.info.keys().filter_map(|c| if let C::User(k) = c { Some(*k) } else { None }).collect();
        consts.sort_unstable();
        for ty in gamma {
            let mut mine = Vec::new();
            let (tys, res) = self.hol.types.args(ty);
            let new = || Making { tys: tys.clone(), ptys: Vec::new() };
            let mut add = |m: Making, body: Tm| mine.push((m.tys, m.ptys, body));
            if res == O {
                for c in [C::True, C::False] {
                    add(new(), Tm::c(c));
                }
                for i in 0..tys.len() {
                    for j in i + 1..tys.len() {
                        if tys[i] == tys[j] {
                            let m = new();
                            let b = equal(tys[i], m.var(i), m.var(j));
                            add(m, b);
                        }
                    }
                    if tys[i] != O {
                        let mut m = new();
                        let y = m.param(tys[i]);
                        let b = equal(tys[i], m.var(i), y);
                        add(m, b);
                    }
                }
                let mut m = new();
                let h = m.param(ty);
                let b = Tm::op(C::Not, [m.at_vars(h)]);
                add(m, b);
                for c in [C::And, C::Or] {
                    let mut m = new();
                    let (g, h) = (m.param(ty), m.param(ty));
                    let b = Tm::op(c, [m.at_vars(g), m.at_vars(h)]);
                    add(m, b);
                }
            }
            for i in 0..tys.len() {
                self.headed(Head::Var(i), tys[i], &tys, res, &mut mine);
            }
            for &k in &consts {
                let c = C::User(k);
                let tc = self.info[&c].ty;
                self.headed(Head::Const(c), tc, &tys, res, &mut mine);
            }
            for d in self.delta.clone() {
                self.headed(Head::Param, d, &tys, res, &mut mine);
            }
            mine.truncate(MAX_TYPE);
            out.extend(mine);
        }
        out.truncate(max);
        out
    }

    /// The templates over variables of types `tys` with head `head`, of type
    /// `th`, and value of type `res`.
    fn headed(&self, head: Head, th: Ty, tys: &[Ty], res: Ty, out: &mut Vec<Template>) {
        let (args, r) = self.hol.types.args(th);
        if r != res {
            return;
        }
        // each argument: a variable, or a parameter (None)
        let mut choices: Vec<Vec<Option<usize>>> = vec![Vec::new()];
        for &a in &args {
            let mut next = Vec::new();
            for c in &choices {
                for v in (0..tys.len()).filter(|&i| tys[i] == a).map(Some).chain([None]) {
                    let mut c = c.clone();
                    c.push(v);
                    next.push(c);
                }
            }
            choices = next;
            if choices.len() > 64 {
                return;
            }
        }
        // those that use many different variables first
        choices.sort_by_key(|c| {
            let mut used: Vec<usize> = c.iter().flatten().copied().collect();
            let n = used.len();
            used.sort_unstable();
            used.dedup();
            (usize::MAX - used.len(), usize::MAX - n)
        });
        let mut n = 0;
        for c in choices {
            let constant = c.iter().all(Option::is_none);
            if constant && !matches!(head, Head::Var(_)) && !(args.is_empty() && matches!(head, Head::Param))
            {
                continue;
            }
            let mut m = Making { tys: tys.to_vec(), ptys: Vec::new() };
            let mut t = match head {
                Head::Const(k) => Tm::c(k),
                Head::Param => m.param(th),
                Head::Var(i) => m.var(i),
            };
            for (&a, v) in args.iter().zip(&c) {
                let x = match v {
                    Some(i) => m.var(*i),
                    None => m.param(a),
                };
                t = Tm::app(t, x);
            }
            // a parameter at the variables is that parameter
            if matches!(head, Head::Param) && eta(&t, tys.len()) {
                continue;
            }
            out.push((m.tys, m.ptys, t));
            n += 1;
            if n == MAX_HEAD {
                break;
            }
        }
    }
}

/// The lambda terms that the formulas suggest.
struct Found {
    /// The types wanted.
    gamma: Vec<Ty>,
    by_type: FxHashMap<Ty, Vec<Template>>,
    seen: FxHashSet<(Vec<Ty>, Tm)>,
}

impl Encoder {
    fn found(&mut self, forms: &[Tm]) -> Vec<Template> {
        let gamma: Vec<Ty> =
            self.gamma.iter().copied().filter(|&t| self.hol.types.split(t).is_some()).collect();
        let mut found = Found { gamma, by_type: FxHashMap::default(), seen: FxHashSet::default() };
        for (t, env) in std::mem::take(&mut self.named) {
            self.suggest(&t, &mut env.clone(), &mut found);
        }
        for f in forms {
            self.find(f, &mut Vec::new(), &mut found);
        }
        let mut out = Vec::new();
        for ty in &found.gamma {
            let mut mine = found.by_type.remove(ty).unwrap_or_default();
            mine.sort_by_key(|t| t.2.size());
            mine.truncate(MAX_FOUND_TYPE);
            out.extend(mine);
        }
        out.truncate(MAX_FOUND);
        out
    }

    /// `t`, a lambda term in the scope `env`, if it is one to try.
    fn suggest(&mut self, t: &Tm, env: &mut Vec<Ty>, found: &mut Found) {
        let ty = self.type_of(t, env);
        if t.size() > MAX_FOUND_SIZE || !found.gamma.contains(&ty) {
            return;
        }
        let Some(mut t) = self.nf(t).map(|t| with_binders(&t)) else { return };
        if let (T::C(C::Choice(_)), Some((a, _))) = (t.t(), self.hol.types.split(ty)) {
            t = Tm::lam(a, Tm::app(t, Tm::b(0)));
        }
        if !matches!(t.t(), T::L(..)) {
            return;
        }
        let ((tys, body), _, ptys) = self.shape(&t, env);
        let n = tys.len();
        if matches!(body.t(), T::C(C::Param(_)) | T::L(..)) || eta(&body, n) && is_param(&body.spine().0) {
            return;
        }
        let form = self.hol.types.args(ty).1 == O && self.hol.types.args(ty).0.len() == n;
        if self.fits(&body, form) && found.seen.insert((tys.clone(), body.clone())) {
            found.by_type.entry(ty).or_default().push((tys, ptys, body));
        }
    }

    /// Can `t` be translated, as a formula or as a term, with the symbols
    /// as they are?
    fn fits(&mut self, t: &Tm, form: bool) -> bool {
        if let T::L(_, b) = t.t() {
            let form = self.is_formula(b);
            return self.fits(b, form);
        }
        let (h, args) = t.spine();
        let (term, args_are) = match (h.t(), args.len(), form) {
            (T::C(C::Not), 1, true) | (T::C(C::And | C::Or | C::Imp | C::Iff), 2, true) => (None, true),
            (T::C(C::All(_) | C::Ex(_)), 1, true) => (None, false),
            (T::C(C::True | C::False), 0, true) | (T::C(C::Eq(_)), 2, true) => (None, false),
            (T::C(c), ..) => (Some(*c), false),
            _ => (None, false),
        };
        if let Some(c) = term
            && !matches!(c, C::Param(_))
        {
            if matches!(c, C::Choice(_)) && args.len() == 1 && !self.info.contains_key(&c) {
                self.note(c, 1, true);
            }
            match self.info.get(&c) {
                Some(i) if i.arity <= args.len() && (form || i.term) => {}
                _ => return false,
            }
        }
        args.iter().all(|a| self.fits(a, args_are))
    }

    /// Does a connective, an equation or a predicate head `t`?
    fn is_formula(&mut self, t: &Tm) -> bool {
        let (h, args) = t.spine();
        match h.t() {
            T::C(C::Param(_)) | T::B(_) => false,
            T::C(c) => {
                let ty = self.hol.const_ty(*c);
                let (tys, res) = self.hol.types.args(ty);
                res == O && tys.len() == args.len()
            }
            _ => false,
        }
    }

    /// Looks for lambda terms in the formula `t`.
    fn find(&mut self, t: &Tm, env: &mut Vec<Ty>, found: &mut Found) {
        let (h, args) = t.spine();
        match (h.t(), &args[..]) {
            (T::C(C::Not | C::And | C::Or | C::Imp | C::Iff), _) => {
                args.iter().for_each(|a| self.find(a, env, found));
            }
            (T::C(c @ (C::All(ty) | C::Ex(ty))), [f]) => {
                let T::L(_, b) = f.t() else { return };
                // ^ [X1..Xn] : A, from n quantifiers
                let mut tys = vec![*ty];
                let mut body = b.clone();
                for _ in 0..3 {
                    let t = tys.iter().rev().fold(body.clone(), |t, &a| Tm::lam(a, t));
                    self.suggest(&t, env, found);
                    let next = match body.t() {
                        T::A(q, f) => match (q.t(), f.t()) {
                            (T::C(d), T::L(a, b))
                                if matches!(d, C::All(_)) == matches!(c, C::All(_))
                                    && matches!(d, C::All(_) | C::Ex(_)) =>
                            {
                                Some((*a, b.clone()))
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    let Some((a, b)) = next else { break };
                    tys.push(a);
                    body = b;
                }
                if matches!(c, C::Ex(_)) {
                    self.find_choice(*ty, b, env, found);
                }
                env.push(*ty);
                self.find(b, env, found);
                env.pop();
            }
            _ => {
                self.abstractions(t, O, env, found);
                args.iter().for_each(|a| self.find_in_term(a, env, found));
            }
        }
    }

    fn find_in_term(&mut self, t: &Tm, env: &mut Vec<Ty>, found: &mut Found) {
        match t.t() {
            T::A(..) => {
                let ty = self.type_of(t, env);
                self.abstractions(t, ty, env, found);
                t.spine().1.iter().for_each(|a| self.find_in_term(a, env, found));
            }
            T::L(ty, b) => {
                env.push(*ty);
                if self.type_of(b, env) == O {
                    self.find(b, env, found);
                } else {
                    self.find_in_term(b, env, found);
                }
                env.pop();
            }
            T::B(_) | T::C(_) => {}
        }
    }

    /// `? [Y] : A`, of type `ty`: the functions to a `Y` such that `A`.
    fn find_choice(&mut self, ty: Ty, body: &Tm, env: &mut Vec<Ty>, found: &mut Found) {
        for g in found.gamma.clone() {
            let Some(args) = self.arguments(g, ty) else { continue };
            // the variables bound last of the types of the arguments
            let mut vars: Vec<Tm> = Vec::new();
            for &a in args.iter().rev() {
                let v =
                    (0..env.len()).find(|&i| env[env.len() - 1 - i] == a && !vars.contains(&Tm::b(i as u32)));
                vars.extend(v.map(|i| Tm::b(i as u32)));
            }
            vars.reverse();
            if vars.len() < args.len() {
                continue;
            }
            let t = Tm::op(C::Choice(ty), [Tm::lam(ty, body.clone())]);
            self.suggest(&abstract_terms(&t, &vars, &args), env, found);
        }
    }

    /// The functions that a term of type `ty` makes of its subterms.
    fn abstractions(&mut self, t: &Tm, ty: Ty, env: &mut Vec<Ty>, found: &mut Found) {
        if t.size() > MAX_FOUND_SIZE {
            return;
        }
        let mut subterms: Vec<(Tm, Ty)> = Vec::new();
        self.subterms(t, env, &mut subterms);
        for g in found.gamma.clone() {
            let Some(args) = self.arguments(g, ty).filter(|a| a.len() <= 3) else { continue };
            let mut choices: Vec<Vec<Tm>> = vec![Vec::new()];
            for &a in &args {
                let mine: Vec<Tm> = subterms.iter().filter(|x| x.1 == a).map(|x| x.0.clone()).collect();
                let mut next = Vec::new();
                for c in &choices {
                    for x in mine.iter().filter(|x| !c.contains(x)).take(MAX_SUBTERMS) {
                        next.push(c.iter().chain([x]).cloned().collect());
                    }
                }
                choices = next;
                choices.truncate(MAX_SUBTERMS * MAX_SUBTERMS);
            }
            for c in choices {
                self.suggest(&abstract_terms(t, &c, &args), env, found);
            }
        }
    }

    /// The types `a1..an`, one at least, if `fun` is `a1 > .. > an > ty`.
    fn arguments(&self, fun: Ty, ty: Ty) -> Option<Vec<Ty>> {
        let mut args = Vec::new();
        let mut res = fun;
        while let Some((a, b)) = self.hol.types.split(res).filter(|_| res != ty) {
            args.push(a);
            res = b;
        }
        (res == ty && !args.is_empty()).then_some(args)
    }

    /// The subterms of `t` in the scope `env`, outside lambda terms.
    fn subterms(&mut self, t: &Tm, env: &mut Vec<Ty>, out: &mut Vec<(Tm, Ty)>) {
        let (h, args) = t.spine();
        if matches!(h.t(), T::B(_)) && !args.is_empty() {
            let ty = self.type_of(&h, env);
            if !out.iter().any(|x| x.0 == h) {
                out.push((h, ty));
            }
        }
        for a in &args {
            if !out.iter().any(|x| x.0 == *a) && !matches!(a.t(), T::L(..)) {
                let ty = self.type_of(a, env);
                out.push((a.clone(), ty));
            }
            self.subterms(a, env, out);
        }
    }
}

/// `^ [X1..Xn] : t`, where the variables, of types `tys`, replace the terms
/// `xs`.
fn abstract_terms(t: &Tm, xs: &[Tm], tys: &[Ty]) -> Tm {
    fn go(t: &Tm, xs: &[Tm], d: u32) -> Tm {
        let n = xs.len() as u32;
        if let Some(i) = xs.iter().position(|x| x.shift(d as i32, 0) == *t) {
            return Tm::b(d + n - 1 - i as u32);
        }
        match t.t() {
            T::B(j) if *j >= d => Tm::b(j + n),
            T::B(_) | T::C(_) => t.clone(),
            T::A(f, x) => Tm::app(go(f, xs, d), go(x, xs, d)),
            T::L(ty, b) => Tm::lam(*ty, go(b, xs, d + 1)),
        }
    }
    tys.iter().rev().fold(go(t, xs, 0), |t, &a| Tm::lam(a, t))
}

/// `t`, where every quantifier, and choice, has its binder.
fn with_binders(t: &Tm) -> Tm {
    match t.t() {
        T::B(_) | T::C(_) => t.clone(),
        T::L(ty, b) => Tm::lam(*ty, with_binders(b)),
        T::A(f, x) => {
            let x = match (f.t(), x.t()) {
                (T::C(C::All(_) | C::Ex(_) | C::Choice(_)), T::L(..)) => with_binders(x),
                (T::C(C::All(ty) | C::Ex(ty) | C::Choice(ty)), _) => {
                    Tm::lam(*ty, with_binders(&Tm::app(x.shift(1, 0), Tm::b(0))))
                }
                _ => with_binders(x),
            };
            Tm::app(with_binders(f), x)
        }
    }
}

fn is_param(t: &Tm) -> bool {
    matches!(t.t(), T::C(C::Param(_)))
}

fn equal(ty: Ty, a: Tm, b: Tm) -> Tm {
    Tm::op(if ty == O { C::Iff } else { C::Eq(ty) }, [a, b])
}

/// Is `t` some head at the `n` variables in order?
fn eta(t: &Tm, n: usize) -> bool {
    let (_, args) = t.spine();
    args.len() == n && args.iter().enumerate().all(|(i, a)| *a.t() == T::B((n - 1 - i) as u32))
}
