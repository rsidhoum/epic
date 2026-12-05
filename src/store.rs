//! Hash-consed syntax: symbols, terms, atoms, quantifier-free formulas and
//! canonical epsilon types.
//!
//! Everything is interned, so structural equality is id equality.
//!
//! # Epsilon terms
//!
//! An epsilon term `eps x. A` is stored through its *canonical type*: every
//! maximal subterm of `A` that does not contain `x` is abstracted, in order
//! of first occurrence and one parameter per distinct subterm, into a
//! parameter variable `X1..Xn`, and `x` becomes `X0`. The canonical body
//! determines a symbol `eps_k` of arity `n`, and the term is the ordinary
//! application `eps_k(s1,..,sn)` of that symbol to the abstracted subterms.
//!
//! Alpha-equivalent epsilon terms are the same `TermId`, and the
//! representation is stable under substitution for variables other than
//! `x`, so plain substitution is capture-avoiding substitution.
//!
//! One parameter per *occurrence* also identifies terms that only coincide
//! after a substitution, such as `eps y. q(y,U,V)[U,V := a]` and
//! `eps y. q(y,a,a)`, but the arity of nested types then grows
//! exponentially with the quantifier depth. With shared parameters these
//! are two terms, as they would be two Skolem terms: harmless for the
//! translation of a first-order problem, where all the terms of a
//! quantifier occurrence have one type, but incomplete for epsilon terms
//! written in the input, whose identity is that of the epsilon calculus.
//! So `per_occurrence` is set, and parameters are one per occurrence, when
//! the input has epsilon terms.

use rustc_hash::FxHashMap;

pub type SymId = u32;
pub type TermId = u32;
pub type AtomId = u32;
pub type FId = u32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SymKind {
    Func,
    Pred,
    /// The symbol of the epsilon type with this index.
    Eps(u32),
}

#[derive(Clone)]
pub struct Symbol {
    pub name: String,
    pub arity: u32,
    pub kind: SymKind,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum TermNode {
    Var(u32),
    App(SymId, Box<[TermId]>),
}

#[derive(Clone)]
pub struct TermInfo {
    pub node: TermNode,
    pub ground: bool,
    /// Size of the term, where an epsilon term counts as one symbol over
    /// its largest argument (saturating).
    pub weight: u32,
    /// Nesting depth of epsilon symbols.
    pub eps_depth: u32,
}

#[derive(Clone)]
pub struct AtomInfo {
    pub pred: SymId,
    pub args: Box<[TermId]>,
    pub ground: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum FNode {
    True,
    False,
    Atom(AtomId),
    Not(FId),
    And(Box<[FId]>),
    Or(Box<[FId]>),
    Imp(FId, FId),
    Iff(FId, FId),
}

/// A canonical epsilon type `eps_k(X1..Xn) := eps X0. body`.
#[derive(Clone)]
pub struct EpsType {
    pub sym: SymId,
    pub nparams: u32,
    /// Canonical body over the variables `X0..Xn`.
    pub body: FId,
    /// May this type need critical instances? `false` only for types that
    /// come exclusively from quantifiers of existential force, whose epsilon
    /// terms behave like Skolem terms.
    pub gamma: bool,
}

/// State of one canonicalization.
#[derive(Default)]
struct Canon {
    x: u32,
    params: Vec<TermId>,
    has_x: FxHashMap<TermId, bool>,
    terms: FxHashMap<TermId, TermId>,
    forms: FxHashMap<FId, FId>,
}

/// The sizes of the tables of a store at some point (see `import_term`).
#[derive(Clone, Copy)]
pub struct Mark {
    syms: usize,
    terms: usize,
    forms: usize,
    types: usize,
}

/// What `import_term` has rebuilt so far: old id to new id.
#[derive(Default)]
pub struct Imported {
    syms: FxHashMap<SymId, SymId>,
    terms: FxHashMap<TermId, TermId>,
    forms: FxHashMap<FId, FId>,
    types: FxHashMap<u32, u32>,
}

#[derive(Default, Clone)]
pub struct Store {
    pub syms: Vec<Symbol>,
    sym_map: FxHashMap<(String, u32, bool), SymId>,
    pub terms: Vec<TermInfo>,
    /// Terms by the hash of their node; `term_more` holds the rare terms
    /// whose hash is already taken.
    term_map: FxHashMap<u64, TermId>,
    term_more: FxHashMap<u64, Vec<TermId>>,
    pub atoms: Vec<AtomInfo>,
    atom_map: FxHashMap<(SymId, Box<[TermId]>), AtomId>,
    pub forms: Vec<FNode>,
    form_ground: Vec<bool>,
    form_map: FxHashMap<FNode, FId>,
    pub types: Vec<EpsType>,
    type_map: FxHashMap<FId, u32>,
    /// One parameter per occurrence instead of per distinct subterm (set when
    /// the input has epsilon terms of its own; see the module comment).
    pub per_occurrence: bool,
}

impl Store {
    pub fn new() -> Self {
        let mut s = Store::default();
        s.form(FNode::True);
        s.form(FNode::False);
        s
    }

    // ---- symbols

    pub fn sym(&mut self, name: &str, arity: u32, pred: bool) -> SymId {
        let key = (name.to_string(), arity, pred);
        if let Some(&id) = self.sym_map.get(&key) {
            return id;
        }
        let id = self.syms.len() as SymId;
        self.syms.push(Symbol {
            name: name.to_string(),
            arity,
            kind: if pred { SymKind::Pred } else { SymKind::Func },
        });
        self.sym_map.insert(key, id);
        id
    }

    /// The epsilon type of a symbol, if it is an epsilon symbol.
    pub fn eps_type_of_sym(&self, s: SymId) -> Option<u32> {
        match self.syms[s as usize].kind {
            SymKind::Eps(k) => Some(k),
            _ => None,
        }
    }

    /// The epsilon type of a term, if it is an epsilon term.
    pub fn eps_type(&self, t: TermId) -> Option<u32> {
        match &self.terms[t as usize].node {
            TermNode::App(s, _) => self.eps_type_of_sym(*s),
            _ => None,
        }
    }

    // ---- terms

    fn node_hash(f: Option<SymId>, v: u32, args: &[TermId]) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = rustc_hash::FxHasher::default();
        match f {
            None => (0u8, v).hash(&mut h),
            Some(f) => {
                (1u8, f).hash(&mut h);
                args.hash(&mut h);
            }
        }
        h.finish()
    }

    fn is_node(&self, id: TermId, f: Option<SymId>, v: u32, args: &[TermId]) -> bool {
        match (&self.terms[id as usize].node, f) {
            (TermNode::Var(w), None) => *w == v,
            (TermNode::App(g, xs), Some(f)) => *g == f && &xs[..] == args,
            _ => false,
        }
    }

    fn find_node(&self, h: u64, f: Option<SymId>, v: u32, args: &[TermId]) -> Option<TermId> {
        let &id = self.term_map.get(&h)?;
        if self.is_node(id, f, v, args) {
            return Some(id);
        }
        self.term_more.get(&h)?.iter().copied().find(|&id| self.is_node(id, f, v, args))
    }

    fn insert_node(&mut self, h: u64, node: TermNode) -> TermId {
        let (ground, weight, eps_depth) = match &node {
            TermNode::Var(_) => (false, 1, 0),
            TermNode::App(s, args) => {
                // An epsilon term counts as one symbol over its largest
                // argument: the arguments of the terms of one quantifier
                // block repeat each other, and their tree size grows
                // exponentially with the length of the block.
                let eps = self.eps_type_of_sym(*s).is_some();
                let mut g = true;
                let mut w = 0u32;
                let mut d = 0u32;
                for &a in args.iter() {
                    let i = &self.terms[a as usize];
                    g &= i.ground;
                    w = if eps { w.max(i.weight) } else { w.saturating_add(i.weight) };
                    d = d.max(i.eps_depth);
                }
                if eps {
                    d += 1;
                }
                (g, w.saturating_add(1), d)
            }
        };
        let id = self.terms.len() as TermId;
        self.terms.push(TermInfo { node, ground, weight, eps_depth });
        if self.term_map.contains_key(&h) {
            self.term_more.entry(h).or_default().push(id);
        } else {
            self.term_map.insert(h, id);
        }
        id
    }

    pub fn var(&mut self, v: u32) -> TermId {
        let h = Self::node_hash(None, v, &[]);
        match self.find_node(h, None, v, &[]) {
            Some(id) => id,
            None => self.insert_node(h, TermNode::Var(v)),
        }
    }

    pub fn app(&mut self, f: SymId, args: Vec<TermId>) -> TermId {
        debug_assert_eq!(self.syms[f as usize].arity as usize, args.len());
        let h = Self::node_hash(Some(f), 0, &args);
        match self.find_node(h, Some(f), 0, &args) {
            Some(id) => id,
            None => self.insert_node(h, TermNode::App(f, args.into_boxed_slice())),
        }
    }

    /// The application `f(args)` if the store has it; never creates it.
    pub fn find_app(&self, f: SymId, args: &[TermId]) -> Option<TermId> {
        self.find_node(Self::node_hash(Some(f), 0, args), Some(f), 0, args)
    }

    /// `app`, without allocating when the term exists already.
    pub fn app_slice(&mut self, f: SymId, args: &[TermId]) -> TermId {
        debug_assert_eq!(self.syms[f as usize].arity as usize, args.len());
        let h = Self::node_hash(Some(f), 0, args);
        match self.find_node(h, Some(f), 0, args) {
            Some(id) => id,
            None => self.insert_node(h, TermNode::App(f, args.into())),
        }
    }

    /// The `i`-th argument of an application.
    fn arg(&self, t: TermId, i: usize) -> TermId {
        match &self.terms[t as usize].node {
            TermNode::App(_, args) => args[i],
            TermNode::Var(_) => unreachable!("a variable has no arguments"),
        }
    }

    pub fn is_ground(&self, t: TermId) -> bool {
        self.terms[t as usize].ground
    }

    pub fn is_var(&self, t: TermId) -> Option<u32> {
        match self.terms[t as usize].node {
            TermNode::Var(v) => Some(v),
            _ => None,
        }
    }

    fn contains_var(&self, t: TermId, x: u32, memo: &mut FxHashMap<TermId, bool>) -> bool {
        let info = &self.terms[t as usize];
        if info.ground {
            return false;
        }
        match &info.node {
            TermNode::Var(v) => *v == x,
            TermNode::App(_, args) => {
                if let Some(&r) = memo.get(&t) {
                    return r;
                }
                let args = args.clone();
                let r = args.iter().any(|&a| self.contains_var(a, x, memo));
                memo.insert(t, r);
                r
            }
        }
    }

    /// Simultaneous substitution; `env(v)` gives the replacement of `Var(v)`.
    pub fn subst_term(
        &mut self,
        t: TermId,
        env: &dyn Fn(u32) -> Option<TermId>,
        memo: &mut FxHashMap<TermId, TermId>,
    ) -> TermId {
        if self.terms[t as usize].ground {
            return t;
        }
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let r = match &self.terms[t as usize].node {
            TermNode::Var(v) => env(*v).unwrap_or(t),
            &TermNode::App(f, ref args) => {
                let n = args.len();
                if n <= 8 {
                    let mut buf = [0 as TermId; 8];
                    for i in 0..n {
                        buf[i] = self.subst_term(self.arg(t, i), env, memo);
                    }
                    self.app_slice(f, &buf[..n])
                } else {
                    let mut new = Vec::with_capacity(n);
                    for i in 0..n {
                        new.push(self.subst_term(self.arg(t, i), env, memo));
                    }
                    self.app(f, new)
                }
            }
        };
        memo.insert(t, r);
        r
    }

    // ---- atoms

    pub fn atom(&mut self, pred: SymId, args: Vec<TermId>) -> AtomId {
        let key = (pred, args.into_boxed_slice());
        if let Some(&id) = self.atom_map.get(&key) {
            return id;
        }
        let ground = key.1.iter().all(|&a| self.terms[a as usize].ground);
        let id = self.atoms.len() as AtomId;
        self.atoms.push(AtomInfo { pred, args: key.1.clone(), ground });
        self.atom_map.insert(key, id);
        id
    }

    /// The atom `pred(args)` if the store has it; never creates it.
    pub fn find_atom(&self, pred: SymId, args: &[TermId]) -> Option<AtomId> {
        self.atom_map.get(&(pred, Box::<[TermId]>::from(args))).copied()
    }

    pub fn subst_atom(
        &mut self,
        a: AtomId,
        env: &dyn Fn(u32) -> Option<TermId>,
        memo: &mut FxHashMap<TermId, TermId>,
    ) -> AtomId {
        if self.atoms[a as usize].ground {
            return a;
        }
        let pred = self.atoms[a as usize].pred;
        let args = self.atoms[a as usize].args.clone();
        let new: Vec<TermId> = args.iter().map(|&t| self.subst_term(t, env, memo)).collect();
        self.atom(pred, new)
    }

    // ---- formulas

    pub const TRUE: FId = 0;
    pub const FALSE: FId = 1;

    pub fn form(&mut self, node: FNode) -> FId {
        if let Some(&id) = self.form_map.get(&node) {
            return id;
        }
        let ground = match &node {
            FNode::True | FNode::False => true,
            FNode::Atom(a) => self.atoms[*a as usize].ground,
            FNode::Not(a) => self.form_ground[*a as usize],
            FNode::And(xs) | FNode::Or(xs) => xs.iter().all(|&x| self.form_ground[x as usize]),
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                self.form_ground[*a as usize] && self.form_ground[*b as usize]
            }
        };
        let id = self.forms.len() as FId;
        self.forms.push(node.clone());
        self.form_ground.push(ground);
        self.form_map.insert(node, id);
        id
    }

    pub fn f_atom(&mut self, a: AtomId) -> FId {
        self.form(FNode::Atom(a))
    }
    pub fn f_not(&mut self, a: FId) -> FId {
        self.form(FNode::Not(a))
    }
    pub fn f_and(&mut self, xs: Vec<FId>) -> FId {
        match xs.len() {
            0 => Self::TRUE,
            1 => xs[0],
            _ => self.form(FNode::And(xs.into_boxed_slice())),
        }
    }
    pub fn f_or(&mut self, xs: Vec<FId>) -> FId {
        match xs.len() {
            0 => Self::FALSE,
            1 => xs[0],
            _ => self.form(FNode::Or(xs.into_boxed_slice())),
        }
    }
    pub fn f_imp(&mut self, a: FId, b: FId) -> FId {
        self.form(FNode::Imp(a, b))
    }
    pub fn f_iff(&mut self, a: FId, b: FId) -> FId {
        self.form(FNode::Iff(a, b))
    }

    pub fn form_is_ground(&self, f: FId) -> bool {
        self.form_ground[f as usize]
    }

    pub fn subst_form(
        &mut self,
        f: FId,
        env: &dyn Fn(u32) -> Option<TermId>,
        tmemo: &mut FxHashMap<TermId, TermId>,
        fmemo: &mut FxHashMap<FId, FId>,
    ) -> FId {
        if self.form_ground[f as usize] {
            return f;
        }
        if let Some(&r) = fmemo.get(&f) {
            return r;
        }
        let r = match self.forms[f as usize].clone() {
            FNode::True | FNode::False => f,
            FNode::Atom(a) => {
                let a2 = self.subst_atom(a, env, tmemo);
                self.f_atom(a2)
            }
            FNode::Not(a) => {
                let a2 = self.subst_form(a, env, tmemo, fmemo);
                self.f_not(a2)
            }
            FNode::And(xs) => {
                let ys = xs.iter().map(|&x| self.subst_form(x, env, tmemo, fmemo)).collect();
                self.f_and(ys)
            }
            FNode::Or(xs) => {
                let ys = xs.iter().map(|&x| self.subst_form(x, env, tmemo, fmemo)).collect();
                self.f_or(ys)
            }
            FNode::Imp(a, b) => {
                let a2 = self.subst_form(a, env, tmemo, fmemo);
                let b2 = self.subst_form(b, env, tmemo, fmemo);
                self.f_imp(a2, b2)
            }
            FNode::Iff(a, b) => {
                let a2 = self.subst_form(a, env, tmemo, fmemo);
                let b2 = self.subst_form(b, env, tmemo, fmemo);
                self.f_iff(a2, b2)
            }
        };
        fmemo.insert(f, r);
        r
    }

    /// `f[x := by]`
    pub fn subst1(&mut self, f: FId, x: u32, by: TermId) -> FId {
        let env = move |v: u32| if v == x { Some(by) } else { None };
        self.subst_form(f, &env, &mut FxHashMap::default(), &mut FxHashMap::default())
    }

    // ---- epsilon types

    /// The representation of `eps x. body`. `body` may contain other free
    /// variables, and so may the result. `gamma` says whether this
    /// occurrence may need critical instances.
    pub fn epsilon(&mut self, x: u32, body: FId, gamma: bool) -> TermId {
        let mut c = Canon { x, ..Canon::default() };
        let canon = self.canon_form(body, &mut c);
        let params = c.params;
        let k = self.intern_type(canon, params.len() as u32, gamma);
        let sym = self.types[k as usize].sym;
        self.app(sym, params)
    }

    /// The type of the canonical body `canon`, made if it is new.
    fn intern_type(&mut self, canon: FId, nparams: u32, gamma: bool) -> u32 {
        match self.type_map.get(&canon) {
            Some(&k) => {
                self.types[k as usize].gamma |= gamma;
                k
            }
            None => {
                let k = self.types.len() as u32;
                let sym = self.syms.len() as SymId;
                self.syms.push(Symbol { name: format!("eps{}", k), arity: nparams, kind: SymKind::Eps(k) });
                self.types.push(EpsType { sym, nparams, body: canon, gamma });
                self.type_map.insert(canon, k);
                k
            }
        }
    }

    // ---- import from a copy

    /// The sizes of the tables, for `import_term`.
    pub fn mark(&self) -> Mark {
        Mark { syms: self.syms.len(), terms: self.terms.len(), forms: self.forms.len(), types: self.types.len() }
    }

    /// The term `t` of `from` rebuilt in this store, where `from` began as
    /// a copy of this store when its tables had the sizes `mark`. Tables
    /// only grow, so an id below the mark means the same in both, and
    /// only the newer terms, atoms, formulas, symbols and types are
    /// rebuilt (`memo` keeps those done). Staged cuts (`--cuts`) keep the
    /// critical instances of a stage so, without the rest of its store.
    pub fn import_term(&mut self, from: &Store, mark: Mark, t: TermId, memo: &mut Imported) -> TermId {
        if (t as usize) < mark.terms {
            return t;
        }
        if let Some(&u) = memo.terms.get(&t) {
            return u;
        }
        let u = match &from.terms[t as usize].node {
            TermNode::Var(v) => self.var(*v),
            TermNode::App(f, args) => {
                let g = self.import_sym(from, mark, *f, memo);
                let mut xs = Vec::with_capacity(args.len());
                for &a in args.iter() {
                    xs.push(self.import_term(from, mark, a, memo));
                }
                self.app(g, xs)
            }
        };
        memo.terms.insert(t, u);
        u
    }

    fn import_sym(&mut self, from: &Store, mark: Mark, f: SymId, memo: &mut Imported) -> SymId {
        if (f as usize) < mark.syms {
            return f;
        }
        if let Some(&g) = memo.syms.get(&f) {
            return g;
        }
        let s = &from.syms[f as usize];
        let g = match s.kind {
            SymKind::Eps(k) => {
                let k = self.import_type(from, mark, k, memo);
                self.types[k as usize].sym
            }
            SymKind::Pred => self.sym(&s.name, s.arity, true),
            SymKind::Func => self.sym(&s.name, s.arity, false),
        };
        memo.syms.insert(f, g);
        g
    }

    fn import_type(&mut self, from: &Store, mark: Mark, k: u32, memo: &mut Imported) -> u32 {
        if (k as usize) < mark.types {
            return k;
        }
        if let Some(&j) = memo.types.get(&k) {
            return j;
        }
        let ty = &from.types[k as usize];
        let body = self.import_form(from, mark, ty.body, memo);
        let j = self.intern_type(body, ty.nparams, ty.gamma);
        memo.types.insert(k, j);
        j
    }

    fn import_form(&mut self, from: &Store, mark: Mark, f: FId, memo: &mut Imported) -> FId {
        if (f as usize) < mark.forms {
            return f;
        }
        if let Some(&g) = memo.forms.get(&f) {
            return g;
        }
        let node = match &from.forms[f as usize] {
            FNode::True => FNode::True,
            FNode::False => FNode::False,
            FNode::Atom(a) => {
                let a = &from.atoms[*a as usize];
                let pred = self.import_sym(from, mark, a.pred, memo);
                let mut xs = Vec::with_capacity(a.args.len());
                for &x in a.args.iter() {
                    xs.push(self.import_term(from, mark, x, memo));
                }
                FNode::Atom(self.atom(pred, xs))
            }
            FNode::Not(a) => FNode::Not(self.import_form(from, mark, *a, memo)),
            FNode::And(xs) | FNode::Or(xs) => {
                let mut ys = Vec::with_capacity(xs.len());
                for &x in xs.iter() {
                    ys.push(self.import_form(from, mark, x, memo));
                }
                if matches!(from.forms[f as usize], FNode::And(_)) {
                    FNode::And(ys.into_boxed_slice())
                } else {
                    FNode::Or(ys.into_boxed_slice())
                }
            }
            FNode::Imp(a, b) => {
                let (a, b) = (self.import_form(from, mark, *a, memo), self.import_form(from, mark, *b, memo));
                FNode::Imp(a, b)
            }
            FNode::Iff(a, b) => {
                let (a, b) = (self.import_form(from, mark, *a, memo), self.import_form(from, mark, *b, memo));
                FNode::Iff(a, b)
            }
        };
        let g = self.form(node);
        memo.forms.insert(f, g);
        g
    }

    fn canon_term(&mut self, t: TermId, c: &mut Canon) -> TermId {
        if self.is_var(t) == Some(c.x) {
            return self.var(0);
        }
        if !self.per_occurrence {
            if let Some(&r) = c.terms.get(&t) {
                return r;
            }
        }
        let r = if !self.contains_var(t, c.x, &mut c.has_x) {
            // one parameter per distinct maximal subterm without x
            c.params.push(t);
            self.var(c.params.len() as u32)
        } else {
            match self.terms[t as usize].node.clone() {
                TermNode::App(f, args) => {
                    let new: Vec<TermId> = args.iter().map(|&a| self.canon_term(a, c)).collect();
                    self.app(f, new)
                }
                TermNode::Var(_) => unreachable!(),
            }
        };
        if !self.per_occurrence {
            c.terms.insert(t, r);
        }
        r
    }

    fn canon_form(&mut self, f: FId, c: &mut Canon) -> FId {
        if !self.per_occurrence {
            if let Some(&r) = c.forms.get(&f) {
                return r;
            }
        }
        let r = match self.forms[f as usize].clone() {
            FNode::True | FNode::False => f,
            FNode::Atom(a) => {
                let pred = self.atoms[a as usize].pred;
                let args = self.atoms[a as usize].args.clone();
                let new: Vec<TermId> = args.iter().map(|&t| self.canon_term(t, c)).collect();
                let a2 = self.atom(pred, new);
                self.f_atom(a2)
            }
            FNode::Not(a) => {
                let a2 = self.canon_form(a, c);
                self.f_not(a2)
            }
            FNode::And(xs) => {
                let ys = xs.iter().map(|&y| self.canon_form(y, c)).collect();
                self.f_and(ys)
            }
            FNode::Or(xs) => {
                let ys = xs.iter().map(|&y| self.canon_form(y, c)).collect();
                self.f_or(ys)
            }
            FNode::Imp(a, b) => {
                let a2 = self.canon_form(a, c);
                let b2 = self.canon_form(b, c);
                self.f_imp(a2, b2)
            }
            FNode::Iff(a, b) => {
                let a2 = self.canon_form(a, c);
                let b2 = self.canon_form(b, c);
                self.f_iff(a2, b2)
            }
        };
        if !self.per_occurrence {
            c.forms.insert(f, r);
        }
        r
    }

    pub fn has_var(&self, t: TermId, x: u32) -> bool {
        if self.terms[t as usize].ground {
            return false;
        }
        match &self.terms[t as usize].node {
            TermNode::Var(v) => *v == x,
            TermNode::App(_, args) => args.iter().any(|&a| self.has_var(a, x)),
        }
    }

    /// Does `n` occur in `t`? (A DAG traversal: terms are shared.)
    pub fn has_subterm(&self, t: TermId, n: TermId) -> bool {
        let wn = self.terms[n as usize].weight;
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![t];
        while let Some(x) = todo.pop() {
            if x == n {
                return true;
            }
            // weights grow strictly from a subterm to the term
            if self.terms[x as usize].weight <= wn || !seen.insert(x) {
                continue;
            }
            if let TermNode::App(_, args) = &self.terms[x as usize].node {
                todo.extend(args.iter().copied());
            }
        }
        false
    }

    /// Raise `n` to one more than the largest variable of `t`.
    pub fn max_var(&self, t: TermId, n: &mut u32) {
        if self.terms[t as usize].ground {
            return;
        }
        match &self.terms[t as usize].node {
            TermNode::Var(v) => *n = (*n).max(*v + 1),
            TermNode::App(_, args) => args.iter().for_each(|&a| self.max_var(a, n)),
        }
    }

    /// Arguments of an application (empty for a variable).
    pub fn args(&self, t: TermId) -> &[TermId] {
        match &self.terms[t as usize].node {
            TermNode::App(_, args) => args,
            _ => &[],
        }
    }

    /// `body[X0 := x0, Xi := args(e)[i-1]]` for an epsilon term `e`.
    pub fn instantiate_body(&mut self, e: TermId, x0: TermId) -> FId {
        let k = self.eps_type(e).expect("not an epsilon term");
        let body = self.types[k as usize].body;
        let args: Vec<TermId> = self.args(e).to_vec();
        let env = move |v: u32| {
            if v == 0 {
                Some(x0)
            } else {
                args.get(v as usize - 1).copied()
            }
        };
        self.subst_form(body, &env, &mut FxHashMap::default(), &mut FxHashMap::default())
    }

    /// The single trusted constructor of critical instances: for a closed
    /// epsilon term `e = eps x. A` and a closed witness `t`, the formula
    /// `A(t) => A(e)`.
    pub fn critical(&mut self, e: TermId, t: TermId) -> FId {
        assert!(self.eps_type(e).is_some(), "critical instance: not an epsilon term");
        assert!(self.is_ground(e) && self.is_ground(t), "critical instance: terms must be closed");
        let at = self.instantiate_body(e, t);
        let ae = self.instantiate_body(e, e);
        self.f_imp(at, ae)
    }

    // ---- printing

    pub fn show_term(&self, t: TermId) -> String {
        match &self.terms[t as usize].node {
            TermNode::Var(v) => format!("X{}", v),
            TermNode::App(f, args) => {
                let name = &self.syms[*f as usize].name;
                if args.is_empty() {
                    name.clone()
                } else {
                    let a: Vec<String> = args.iter().map(|&x| self.show_term(x)).collect();
                    format!("{}({})", name, a.join(","))
                }
            }
        }
    }

    pub fn show_atom(&self, a: AtomId) -> String {
        let info = &self.atoms[a as usize];
        let name = &self.syms[info.pred as usize].name;
        if name == "=" && info.args.len() == 2 {
            format!("({} = {})", self.show_term(info.args[0]), self.show_term(info.args[1]))
        } else if info.args.is_empty() {
            name.clone()
        } else {
            let a: Vec<String> = info.args.iter().map(|&x| self.show_term(x)).collect();
            format!("{}({})", name, a.join(","))
        }
    }

    pub fn show_form(&self, f: FId) -> String {
        match &self.forms[f as usize] {
            FNode::True => "$true".into(),
            FNode::False => "$false".into(),
            FNode::Atom(a) => self.show_atom(*a),
            FNode::Not(a) => format!("~{}", self.show_form(*a)),
            FNode::And(xs) => {
                let v: Vec<String> = xs.iter().map(|&x| self.show_form(x)).collect();
                format!("({})", v.join(" & "))
            }
            FNode::Or(xs) => {
                let v: Vec<String> = xs.iter().map(|&x| self.show_form(x)).collect();
                format!("({})", v.join(" | "))
            }
            FNode::Imp(a, b) => format!("({} => {})", self.show_form(*a), self.show_form(*b)),
            FNode::Iff(a, b) => format!("({} <=> {})", self.show_form(*a), self.show_form(*b)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `p(x)` for the variable `x`, with `a` a constant.
    fn setup() -> (Store, SymId, TermId) {
        let mut st = Store::new();
        let p = st.sym("p", 1, true);
        let a0 = st.sym("a", 0, false);
        let a = st.app(a0, vec![]);
        (st, p, a)
    }

    fn p_of(st: &mut Store, p: SymId, t: TermId) -> FId {
        let at = st.atom(p, vec![t]);
        st.f_atom(at)
    }

    #[test]
    fn alpha_equivalent_terms_are_identical() {
        let (mut st, p, _) = setup();
        let (x, y) = (st.var(100), st.var(200));
        let px = p_of(&mut st, p, x);
        let py = p_of(&mut st, p, y);
        let ex = st.epsilon(100, px, true);
        let ey = st.epsilon(200, py, true);
        assert_eq!(ex, ey);
        assert!(st.is_ground(ex));
    }

    #[test]
    fn parameters_are_abstracted_and_substitution_avoids_capture() {
        let (mut st, p, a) = setup();
        let r = st.sym("r", 2, true);
        let (x, y) = (st.var(100), st.var(200));
        // eps x. r(x, y), with y free
        let rxy = st.atom(r, vec![x, y]);
        let body = st.f_atom(rxy);
        let e = st.epsilon(100, body, true);
        assert!(!st.is_ground(e));
        // substituting y := a gives eps x. r(x, a)
        let f = p_of(&mut st, p, e);
        let g = st.subst1(f, 200, a);
        let rxa = st.atom(r, vec![x, a]);
        let body_a = st.f_atom(rxa);
        let ea = st.epsilon(100, body_a, true);
        let expected = p_of(&mut st, p, ea);
        assert_eq!(g, expected);
    }

    #[test]
    fn critical_instance_has_the_right_shape() {
        let (mut st, p, a) = setup();
        let x = st.var(100);
        let px = p_of(&mut st, p, x);
        let e = st.epsilon(100, px, true);
        let c = st.critical(e, a);
        let pa = p_of(&mut st, p, a);
        let pe = p_of(&mut st, p, e);
        assert_eq!(c, st.f_imp(pa, pe));
    }
}
