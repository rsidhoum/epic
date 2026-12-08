//! From the THF parser's syntax to typed lambda terms.

use super::term::{C, Defs, Norm, O, T, Tm, Ty, Types};
use crate::tptp::{Raw, RawTy, Role, ThfBody, ThfStatement};
use rustc_hash::FxHashMap;

/// The steps that normal forms may take in all.
const FUEL: u64 = 3_000_000;

/// The most steps to the normal form of a definition, and its largest size:
/// beyond, it stays an equation.
const DEF_FUEL: u64 = 20_000;
const DEF_SIZE: u32 = 2_000;

pub struct Const {
    pub name: String,
    pub ty: Ty,
}

/// A statement: its number among those of the file, its role, its formula.
pub struct HolStatement {
    pub source: usize,
    pub role: Role,
    pub form: Tm,
}

pub struct Hol {
    pub types: Types,
    pub consts: Vec<Const>,
    names: FxHashMap<String, u32>,
    pub statements: Vec<HolStatement>,
}

type Scope = Vec<(String, Ty)>;

impl Hol {
    /// The statements, in normal form with their definitions unfolded.
    pub fn new(input: &[ThfStatement]) -> Result<Self, String> {
        let mut me = Hol {
            types: Types::new(),
            consts: Vec::new(),
            names: FxHashMap::default(),
            statements: Vec::new(),
        };
        for s in input {
            if let ThfBody::Type(name, ty) = &s.body {
                if let RawTy::Base(b) = ty
                    && b == "$tType"
                {
                    me.types.base(name);
                    continue;
                }
                let ty = me.ty(ty).map_err(|e| format!("{}: {e}", s.name))?;
                me.names.insert(name.clone(), me.consts.len() as u32);
                me.consts.push(Const { name: name.clone(), ty });
            }
        }
        for (source, s) in input.iter().enumerate() {
            if let ThfBody::Form(raw) = &s.body {
                let role = Role::parse(&s.role_name)
                    .ok_or_else(|| format!("{}: role {} is not supported", s.name, s.role_name))?;
                let (form, ty) = me.elab(raw, &mut Vec::new()).map_err(|e| format!("{}: {e}", s.name))?;
                if ty != O {
                    return Err(format!("{}: not a formula (not supported)", s.name));
                }
                me.statements.push(HolStatement { source, role, form });
            }
        }
        let (defs, used) = me.definitions(input);
        me.statements = me
            .normal(&defs, &used)
            .or_else(|| me.normal(&Defs::default(), &[]))
            .ok_or("the normal form is too large (not supported)")?;
        Ok(me)
    }

    /// The statements in normal form, without those that are definitions.
    fn normal(&self, defs: &Defs, used: &[bool]) -> Option<Vec<HolStatement>> {
        let mut norm = Norm { defs, fuel: FUEL };
        let mut out = Vec::new();
        for (i, s) in self.statements.iter().enumerate() {
            if used.get(i) != Some(&true) {
                out.push(HolStatement { source: s.source, role: s.role, form: norm.nf(&s.form)? });
            }
        }
        Some(out)
    }

    /// The statements `c = t` that define a symbol, as definitions in normal
    /// form, and which statements they are. A symbol is defined once, not in
    /// terms of itself.
    fn definitions(&self, input: &[ThfStatement]) -> (Defs, Vec<bool>) {
        let mut used = vec![false; self.statements.len()];
        let mut raw: Vec<(u32, Tm)> = Vec::new();
        let mut seen = FxHashMap::default();
        for (i, s) in self.statements.iter().enumerate() {
            if s.role != Role::Axiom {
                continue;
            }
            let (h, args) = s.form.spine();
            let (T::C(C::Eq(_) | C::Iff), [l, r]) = (h.t(), &args[..]) else { continue };
            let T::C(C::User(c)) = l.t() else { continue };
            let lambda = matches!(r.t(), T::L(..));
            if !lambda && input[s.source].role_name != "definition" || r.has_const(C::User(*c)) {
                continue;
            }
            if seen.insert(*c, raw.len()).is_none() {
                raw.push((*c, r.clone()));
                used[i] = true;
            } else {
                seen.insert(*c, usize::MAX); // defined twice: the first one counts
            }
        }
        let index: FxHashMap<u32, usize> = raw.iter().enumerate().map(|(k, d)| (d.0, k)).collect();
        // in dependency order; a cyclic definition stays an equation
        let mut state = vec![0u8; raw.len()];
        let mut order = Vec::new();
        for k in 0..raw.len() {
            visit(k, &raw, &index, &mut state, &mut order);
        }
        let mut defs = Defs::default();
        for k in order {
            let t = Norm { defs: &defs, fuel: DEF_FUEL }.nf(&raw[k].1);
            if let Some(t) = t.filter(|t| t.size() <= DEF_SIZE) {
                defs.insert(raw[k].0, t);
            }
        }
        for (i, s) in self.statements.iter().enumerate() {
            if used[i] {
                let (_, args) = s.form.spine();
                if let T::C(C::User(c)) = args[0].t()
                    && !defs.contains_key(c)
                {
                    used[i] = false;
                }
            }
        }
        (defs, used)
    }

    fn ty(&mut self, t: &RawTy) -> Result<Ty, String> {
        Ok(match t {
            RawTy::Base(s) => match s.as_str() {
                "$o" | "$oType" => super::term::O,
                "$i" | "$iType" => super::term::I,
                s if s.starts_with('$') => return Err(format!("type {s} is not supported")),
                s => self.types.base(s),
            },
            RawTy::Fun(a, b) => {
                let (a, b) = (self.ty(a)?, self.ty(b)?);
                self.types.fun(a, b)
            }
        })
    }

    pub fn const_ty(&mut self, c: C) -> Ty {
        let ty = &mut self.types;
        match c {
            C::User(k) => self.consts[k as usize].ty,
            C::True | C::False => O,
            C::Not => ty.fun(O, O),
            C::And | C::Or | C::Imp | C::Iff => ty.funs(&[O, O], O),
            C::Eq(a) => ty.funs(&[a, a], O),
            C::All(a) | C::Ex(a) => {
                let p = ty.fun(a, O);
                ty.fun(p, O)
            }
            C::Choice(a) => {
                let p = ty.fun(a, O);
                ty.fun(p, a)
            }
            C::Param(_) => unreachable!("only inside a lambda term being lifted"),
        }
    }

    fn constant(&mut self, c: C) -> (Tm, Ty) {
        let ty = self.const_ty(c);
        (Tm::c(c), ty)
    }

    fn apply(&mut self, (f, tf): (Tm, Ty), (x, tx): (Tm, Ty)) -> Result<(Tm, Ty), String> {
        match self.types.split(tf) {
            Some((a, b)) if a == tx => Ok((Tm::app(f, x), b)),
            Some((a, _)) => Err(format!(
                "ill-typed: an argument of type {} where {} is expected",
                self.types.show(tx),
                self.types.show(a)
            )),
            None => Err("ill-typed: something applied that is not a function".into()),
        }
    }

    fn elab(&mut self, raw: &Raw, scope: &mut Scope) -> Result<(Tm, Ty), String> {
        match raw {
            Raw::Var(v) => match scope.iter().rev().position(|(n, _)| n == v) {
                Some(i) => Ok((Tm::b(i as u32), scope[scope.len() - 1 - i].1)),
                None => Err(format!("unbound variable {v}")),
            },
            Raw::Bind(b, v, ty, body) => {
                let a = self.ty(ty)?;
                scope.push((v.clone(), a));
                let r = self.elab(body, scope);
                scope.pop();
                let (t, tb) = r?;
                let l = Tm::lam(a, t);
                let tl = self.types.fun(a, tb);
                let c = match *b {
                    "!" => C::All(a),
                    "?" => C::Ex(a),
                    "@+" => C::Choice(a),
                    _ => return Ok((l, tl)),
                };
                let c = self.constant(c);
                self.apply(c, (l, tl))
            }
            Raw::Name(_) | Raw::App(..) => {
                let mut args = Vec::new();
                let mut h = raw;
                while let Raw::App(f, x) = h {
                    args.push(&**x);
                    h = f;
                }
                args.reverse();
                let mut xs = Vec::new();
                for x in args {
                    xs.push(self.elab(x, scope)?);
                }
                self.spine(h, xs, scope)
            }
        }
    }

    /// `h` applied to `xs`.
    fn spine(&mut self, h: &Raw, xs: Vec<(Tm, Ty)>, scope: &mut Scope) -> Result<(Tm, Ty), String> {
        let Raw::Name(name) = h else {
            let mut t = self.elab(h, scope)?;
            for x in xs {
                t = self.apply(t, x)?;
            }
            return Ok(t);
        };
        let first = xs.first().map(|x| x.1);
        let domain = first.and_then(|t| self.types.split(t)).map(|p| p.0);
        let untyped = || format!("{name} without arguments is not supported");
        let c = match name.as_str() {
            "$true" => C::True,
            "$false" => C::False,
            "~" => C::Not,
            "&" => C::And,
            "|" => C::Or,
            "=>" => C::Imp,
            "<=>" => C::Iff,
            "=" | "@=" => match first.ok_or_else(untyped)? {
                O => C::Iff,
                t => C::Eq(t),
            },
            "!!" => C::All(domain.ok_or_else(untyped)?),
            "??" => C::Ex(domain.ok_or_else(untyped)?),
            "@@+" => C::Choice(domain.ok_or_else(untyped)?),
            "<=" | "<~>" | "~|" | "~&" | "!=" => return self.derived(name, xs),
            _ => match self.names.get(name) {
                Some(&k) => C::User(k),
                // distinct objects are individuals
                None if name.starts_with('"') => {
                    self.names.insert(name.clone(), self.consts.len() as u32);
                    self.consts.push(Const { name: name.clone(), ty: super::term::I });
                    C::User(self.consts.len() as u32 - 1)
                }
                None => return Err(format!("symbol {name} without a type is not supported")),
            },
        };
        let mut t = self.constant(c);
        for x in xs {
            t = self.apply(t, x)?;
        }
        Ok(t)
    }

    /// The connectives that stand for others.
    fn derived(&mut self, name: &str, xs: Vec<(Tm, Ty)>) -> Result<(Tm, Ty), String> {
        let a = match xs.first() {
            Some(x) => x.1,
            None if name == "!=" => return Err("!= without arguments is not supported".into()),
            None => O,
        };
        let (x, y) = (Tm::b(1), Tm::b(0));
        let not = |t| Tm::op(C::Not, [t]);
        let body = match name {
            "<=" => Tm::op(C::Imp, [y, x]),
            "<~>" => not(Tm::op(C::Iff, [x, y])),
            "~|" => not(Tm::op(C::Or, [x, y])),
            "~&" => not(Tm::op(C::And, [x, y])),
            _ if a == O => not(Tm::op(C::Iff, [x, y])),
            _ => not(Tm::op(C::Eq(a), [x, y])),
        };
        let mut t = (Tm::lam(a, Tm::lam(a, body)), self.types.funs(&[a, a], O));
        for x in xs {
            t = self.apply(t, x)?;
        }
        Ok(t)
    }
}

fn visit(
    k: usize,
    raw: &[(u32, Tm)],
    index: &FxHashMap<u32, usize>,
    state: &mut [u8],
    order: &mut Vec<usize>,
) {
    fn consts(t: &Tm, out: &mut Vec<u32>) {
        match t.t() {
            T::B(_) => {}
            T::C(C::User(c)) => out.push(*c),
            T::C(_) => {}
            T::A(f, x) => {
                consts(f, out);
                consts(x, out);
            }
            T::L(_, b) => consts(b, out),
        }
    }
    if state[k] != 0 {
        return;
    }
    state[k] = 1;
    let mut cs = Vec::new();
    consts(&raw[k].1, &mut cs);
    let mut cyclic = false;
    for c in cs {
        if let Some(&j) = index.get(&c) {
            visit(j, raw, index, state, order);
            cyclic |= state[j] == 1 || j == k;
        }
    }
    state[k] = if cyclic { 3 } else { 2 };
    if !cyclic {
        order.push(k);
    }
}
