//! The types of the symbols of a translated higher-order problem, and the
//! witnesses that respect them.
//!
//! A first-order term says nothing of its type, and the search unifies
//! terms whatever their types. Most often they agree anyway, as two terms
//! unify only under the same symbol; not so a variable that stands alone on
//! a side of an equation. `$o` having two elements, a proof with a witness
//! of the wrong type may prove anything.

use super::term::Ty;
use crate::store::{AtomId, FId, FNode, Store, SymId, TermId, TermNode};
use crate::tptp::{PForm, PTerm, Statement};
use rustc_hash::{FxHashMap, FxHashSet};

/// By name and arity: the types of the arguments, and of the value. The
/// variables of quantifiers have different names.
#[derive(Default, Clone, Debug)]
pub struct Sorts {
    pub funs: FxHashMap<(String, usize), (Vec<Ty>, Ty)>,
    pub preds: FxHashMap<(String, usize), Vec<Ty>>,
    pub vars: FxHashMap<String, Ty>,
    /// The predicate that makes a formula of a term, and the functions that
    /// apply one to an argument.
    pub holds: String,
    pub aps: FxHashSet<String>,
}

/// A lambda term made in the search, with its definition.
#[derive(Clone)]
pub struct Lambda {
    /// Its symbol and arity; the types of its parameters, and its own.
    pub symbol: (String, usize),
    pub sort: (Vec<Ty>, Ty),
    /// The variables of its definition.
    pub vars: Vec<(String, Ty)>,
    pub definition: Statement,
}

impl Lambda {
    pub fn declare(&self, sorts: &mut Sorts) {
        sorts.funs.insert(self.symbol.clone(), self.sort.clone());
        sorts.vars.extend(self.vars.iter().cloned());
    }
}

/// What a definition defines: a symbol, of some arity, applied to so many
/// further arguments.
#[derive(Clone, Debug)]
pub struct Head {
    pub symbol: String,
    pub arity: usize,
    pub applied: u32,
}

impl Sorts {
    /// What the axiom `f` of a symbol or of a lambda term defines.
    pub fn defines(&self, f: &PForm) -> Option<Head> {
        let mut f = f;
        while let PForm::Forall(_, g) = f {
            f = g;
        }
        let f = match f {
            PForm::Iff(a, _) | PForm::Not(a) => a,
            f => f,
        };
        let mut t = match f {
            PForm::Atom(p, args) if *p == self.holds => args.first()?,
            PForm::Eq(l, _) => l,
            _ => return None,
        };
        let mut applied = 0;
        loop {
            match t {
                PTerm::App(f, args) if args.len() == 2 && self.aps.contains(f) => {
                    applied += 1;
                    t = &args[0];
                }
                PTerm::App(f, args) => {
                    return Some(Head { symbol: f.clone(), arity: args.len(), applied });
                }
                _ => return None,
            }
        }
    }
}

/// What is known of the types of the variables `X0..Xn` of an epsilon type.
#[derive(Clone)]
struct Vars {
    ty: Vec<Option<Ty>>,
    /// Equations between two variables.
    links: Vec<(usize, usize)>,
}

/// Replaces the terms that do not respect the types by constants that do.
pub struct Sorting<'a> {
    pub st: &'a mut Store,
    sorts: &'a Sorts,
    /// The term that stands for any value.
    bot: TermId,
    by_sym: FxHashMap<SymId, Option<(Vec<Ty>, Ty)>>,
    types: FxHashMap<u32, Vars>,
    memo: FxHashMap<(TermId, Option<Ty>), TermId>,
}

impl<'a> Sorting<'a> {
    pub fn new(st: &'a mut Store, sorts: &'a Sorts, bot: TermId) -> Self {
        Sorting {
            st,
            sorts,
            bot,
            by_sym: FxHashMap::default(),
            types: FxHashMap::default(),
            memo: FxHashMap::default(),
        }
    }

    fn fun(&mut self, f: SymId) -> Option<(Vec<Ty>, Ty)> {
        let (st, sorts) = (&self.st, self.sorts);
        let s = &st.syms[f as usize];
        self.by_sym
            .entry(f)
            .or_insert_with(|| sorts.funs.get(&(s.name.clone(), s.arity as usize)).cloned())
            .clone()
    }

    /// Some constant of type `ty`.
    fn any(&mut self, ty: Ty) -> TermId {
        let c = self.st.sym(&format!("epic_any{ty}"), 0, false);
        self.by_sym.insert(c, Some((Vec::new(), ty)));
        self.st.app(c, Vec::new())
    }

    /// The type of a term, if its head tells.
    fn type_of(&mut self, t: TermId) -> Option<Ty> {
        let TermNode::App(f, args) = self.st.terms[t as usize].node.clone() else { return None };
        match self.st.eps_type_of_sym(f) {
            None => self.fun(f).map(|x| x.1),
            Some(k) => self.type_of_choice(k, &args),
        }
    }

    /// The type of the bound variable of `eps_k(args)`.
    fn type_of_choice(&mut self, k: u32, args: &[TermId]) -> Option<Ty> {
        let v = self.vars(k);
        if v.ty[0].is_some() {
            return v.ty[0];
        }
        // as a parameter that it is equated with
        for &(a, b) in &v.links {
            if a == 0 || b == 0 {
                let t = args[(a + b).checked_sub(1)?];
                if let Some(ty) = self.type_of(t) {
                    return Some(ty);
                }
            }
        }
        None
    }

    /// The types of the variables of epsilon type `k`, from where they occur
    /// in its body.
    fn vars(&mut self, k: u32) -> Vars {
        if let Some(v) = self.types.get(&k) {
            return v.clone();
        }
        let ty = self.st.types[k as usize].clone();
        let n = ty.nparams as usize + 1;
        let mut v = Vars { ty: vec![None; n], links: Vec::new() };
        if ty.sort > 0 {
            v.ty[0] = Some(ty.sort - 1);
        }
        self.form(ty.body, &mut v);
        loop {
            let known = v.ty.iter().flatten().count();
            for &(a, b) in &v.links {
                let t = v.ty[a].or(v.ty[b]);
                (v.ty[a], v.ty[b]) = (v.ty[a].or(t), v.ty[b].or(t));
            }
            if v.ty.iter().flatten().count() == known {
                break;
            }
        }
        self.types.insert(k, v.clone());
        v
    }

    fn form(&mut self, f: FId, v: &mut Vars) {
        match self.st.forms[f as usize].clone() {
            FNode::True | FNode::False => {}
            FNode::Not(a) => self.form(a, v),
            FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| self.form(x, v)),
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                self.form(a, v);
                self.form(b, v);
            }
            FNode::Atom(a) => {
                let info = self.st.atoms[a as usize].clone();
                if let Some([x, y]) = self.sides(a) {
                    let var = |st: &Store, t| st.is_var(t).map(|v| v as usize);
                    match (var(self.st, x), var(self.st, y)) {
                        (Some(x), Some(y)) => v.links.push((x, y)),
                        (Some(x), None) => v.ty[x] = v.ty[x].or(self.type_of(y)),
                        (None, Some(y)) => v.ty[y] = v.ty[y].or(self.type_of(x)),
                        (None, None) => {}
                    }
                    self.args(&[x, y], &[None, None], v);
                } else {
                    let s = &self.st.syms[info.pred as usize];
                    let tys = self.sorts.preds.get(&(s.name.clone(), s.arity as usize));
                    let tys: Vec<Option<Ty>> =
                        (0..info.args.len()).map(|i| tys.and_then(|t| t.get(i).copied())).collect();
                    self.args(&info.args, &tys, v);
                }
            }
        }
    }

    fn args(&mut self, args: &[TermId], tys: &[Option<Ty>], v: &mut Vars) {
        for (&t, &ty) in args.iter().zip(tys) {
            if self.st.is_ground(t) {
                continue;
            }
            match self.st.terms[t as usize].node.clone() {
                TermNode::Var(x) => v.ty[x as usize] = v.ty[x as usize].or(ty),
                TermNode::App(f, args) => {
                    let tys = self.arg_types(f, args.len());
                    self.args(&args, &tys, v);
                }
            }
        }
    }

    fn arg_types(&mut self, f: SymId, n: usize) -> Vec<Option<Ty>> {
        match self.st.eps_type_of_sym(f) {
            Some(k) => self.vars(k).ty[1..].to_vec(),
            None => match self.fun(f) {
                Some((tys, _)) => tys.into_iter().map(Some).collect(),
                None => vec![None; n],
            },
        }
    }

    fn sides(&self, a: AtomId) -> Option<[TermId; 2]> {
        let info = &self.st.atoms[a as usize];
        (self.st.syms[info.pred as usize].name == "=" && info.args.len() == 2)
            .then(|| [info.args[0], info.args[1]])
    }

    /// `t` where a term of type `want` is expected.
    fn term(&mut self, t: TermId, want: Option<Ty>) -> TermId {
        if let Some(&r) = self.memo.get(&(t, want)) {
            return r;
        }
        let have = self.type_of(t);
        let r = match (self.st.terms[t as usize].node.clone(), want) {
            (TermNode::Var(_), _) => t,
            (_, Some(ty)) if have != want => self.any(ty),
            (TermNode::App(f, args), _) => {
                let tys = self.arg_types(f, args.len());
                let new: Vec<TermId> = args.iter().zip(tys).map(|(&x, ty)| self.term(x, ty)).collect();
                self.st.app(f, new)
            }
        };
        self.memo.insert((t, want), r);
        r
    }

    /// The epsilon term and the witness of a critical formula.
    pub fn pair(&mut self, e: TermId, t: TermId) -> (TermId, TermId) {
        let e = self.term(e, None);
        let k = self.st.eps_type(e).expect("an epsilon term");
        let args = self.st.args(e).to_vec();
        let ty = self.type_of_choice(k, &args);
        (e, self.term(t, ty))
    }

    pub fn atom(&mut self, a: AtomId) -> AtomId {
        let info = self.st.atoms[a as usize].clone();
        let tys: Vec<Option<Ty>> = match self.sides(a) {
            Some([x, y]) => {
                // `bot` on a side has the type of the other one
                let (tx, ty) = (self.type_of(x), self.type_of(y));
                vec![if x == self.bot { ty } else { None }, if y == self.bot { tx } else { None }]
            }
            None => {
                let s = &self.st.syms[info.pred as usize];
                let tys = self.sorts.preds.get(&(s.name.clone(), s.arity as usize));
                (0..info.args.len()).map(|i| tys.and_then(|t| t.get(i).copied())).collect()
            }
        };
        let new: Vec<TermId> = info.args.iter().zip(tys).map(|(&t, ty)| self.term(t, ty)).collect();
        self.st.atom(info.pred, new)
    }
}
