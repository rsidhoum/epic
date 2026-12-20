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
//!
//! Even then, a term that εpic makes of a formula of its own, to stand for
//! an arbitrary element, is made with shared parameters
//! (`epsilon_shared`): the variable of a derived clause is one. No formula
//! has to find it again as the term of the calculus that it is, and the
//! terms of nested quantifiers, which repeat each other at each occurrence
//! of a variable, then cost what they cost in any other problem.
//!
//! # Names
//!
//! `closed_name` makes the epsilon term `eps x. x = t` of a closed term `t`
//! otherwise: as a constant, the symbol of a type without parameters whose
//! body `X0 = t` keeps `t` whole. The canonical term has `t` as an
//! argument, so every simplification order puts it above `t`; the constant
//! can be below `t`, which then rewrites to it. Names are the one exception
//! to "one `TermId` per epsilon term": the canonical term of the same
//! epsilon term may exist beside the name. That is sound. Two `TermId`s for
//! one epsilon term only lose identifications, and a refutation that
//! treats them as distinct stays one when they are identified. A canonical
//! body holds no closed subterm, so the type of a name is never the type
//! of a canonical body.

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
    /// Its weight in the order on terms (`crate::order`): 1, unless an
    /// input equation defines the symbol (`Store::def_weights`) or the
    /// strategy weighs symbols otherwise (`Store::set_weights`).
    pub weight: u32,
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
    /// Size of the term as a tree (saturating).
    pub size: u32,
    /// Nesting depth of epsilon symbols.
    pub eps_depth: u32,
    /// Weight in the order on terms: the weights of its symbols, 1 per
    /// variable (saturating). The size, unless a symbol weighs more.
    pub kbo: u32,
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
    /// In a higher-order problem, the type of `X0` plus one; 0 if it is not
    /// given, and always in a first-order problem.
    pub sort: u32,
    /// Is it the type of an epsilon term written in the input?
    pub written: bool,
    /// Does the problem have the schemas of the terms of this type
    /// (`crate::raw`)? It is then the type of an epsilon term written in
    /// the input, or of an epsilon term in the body of such a term. The
    /// schemas give the critical formulas that a refutation needs of
    /// these terms, and the searches read them as plain function terms.
    pub raw: bool,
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
    /// Types by their body and sort.
    type_map: FxHashMap<(FId, u32), u32>,
    /// One parameter per occurrence instead of per distinct subterm (set when
    /// the input has epsilon terms of its own; see the module comment).
    pub per_occurrence: bool,
    /// The weight of the function symbols (by name and arity) that an input
    /// equation defines, set before the symbols are made: the definition
    /// then rewrites the symbol away (`crate::tptp::definition_weights`).
    pub def_weights: FxHashMap<(String, u32), u32>,
    /// The precedence of the symbols in the order on terms, if a strategy
    /// sets one in its own copy (`crate::order::Settings`); by default,
    /// by arity, then by id.
    pub precedence: Option<crate::order::Precedence>,
    /// The order on terms is the lexicographic path order, if a strategy
    /// takes it in its own copy (`crate::order::Settings`); by default,
    /// the Knuth-Bendix order.
    pub lpo: bool,
    /// How literals compare in the order, if a strategy (`eres:lcm=`) sets
    /// it in its own copy; by default, by their atoms.
    pub literals: crate::order::Literals,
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
        let weight =
            if pred { 1 } else { self.def_weights.get(&(name.to_string(), arity)).copied().unwrap_or(1) };
        self.syms.push(Symbol {
            name: name.to_string(),
            arity,
            kind: if pred { SymKind::Pred } else { SymKind::Func },
            weight,
        });
        self.sym_map.insert(key, id);
        id
    }

    /// The symbol of this name, arity and kind, if it was made.
    pub fn find_sym(&self, name: &str, arity: u32, pred: bool) -> Option<SymId> {
        self.sym_map.get(&(name.to_string(), arity, pred)).copied()
    }

    /// Every symbol weighs 1 in the order on terms, also those that an
    /// input equation defines (`def_weights`), and the terms made so far
    /// weigh what that gives. For one strategy, on its own copy of the
    /// store: its definitions are then not rewritten away.
    pub fn flat_weights(&mut self) {
        self.def_weights.clear();
        self.syms.iter_mut().for_each(|s| s.weight = 1);
        self.reweigh();
    }

    /// Symbol `f` weighs `w[f]` in the order on terms (at least 1), and
    /// the terms made so far weigh what that gives. For one strategy, on
    /// its own copy of the store (`crate::order::Settings`).
    pub fn set_weights(&mut self, w: &[u32]) {
        self.syms.iter_mut().zip(w).for_each(|(s, &w)| s.weight = w.max(1));
        self.reweigh();
    }

    /// The weight of every term in the order on terms, from the weights of
    /// the symbols.
    fn reweigh(&mut self) {
        // the arguments of a term were made before it
        for t in 0..self.terms.len() {
            if let TermNode::App(f, args) = &self.terms[t].node {
                let w = self.syms[*f as usize].weight;
                let kbo = args.iter().fold(w, |k, &a| k.saturating_add(self.terms[a as usize].kbo));
                self.terms[t].kbo = kbo;
            }
        }
    }

    /// The epsilon type of a symbol, if it is an epsilon symbol.
    pub fn eps_type_of_sym(&self, s: SymId) -> Option<u32> {
        match self.syms[s as usize].kind {
            SymKind::Eps(k) => Some(k),
            _ => None,
        }
    }

    /// Is `t` an epsilon term for which a search may have to find
    /// critical formulas?
    pub fn needs_instances(&self, t: TermId) -> bool {
        self.eps_type(t).is_some_and(|k| self.type_needs_instances(k))
    }

    /// May a search have to find critical formulas for the terms of type
    /// `k`? Not for those of a raw type: the schemas of its terms, which
    /// the search reads, give those that a refutation needs, and the
    /// terms are plain function terms.
    pub fn type_needs_instances(&self, k: u32) -> bool {
        let ty = &self.types[k as usize];
        ty.gamma && !ty.raw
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
        let (ground, weight, size, eps_depth, kbo) = match &node {
            TermNode::Var(_) => (false, 1, 1, 0, 1),
            TermNode::App(s, args) => {
                // An epsilon term counts as one symbol over its largest
                // argument: the arguments of the terms of one quantifier
                // block repeat each other, and their tree size grows
                // exponentially with the length of the block.
                let eps = self.eps_type_of_sym(*s).is_some();
                let mut g = true;
                let mut w = 0u32;
                let mut n = 1u32;
                let mut d = 0u32;
                let mut k = self.syms[*s as usize].weight;
                for &a in args.iter() {
                    let i = &self.terms[a as usize];
                    g &= i.ground;
                    w = if eps { w.max(i.weight) } else { w.saturating_add(i.weight) };
                    n = n.saturating_add(i.size);
                    d = d.max(i.eps_depth);
                    k = k.saturating_add(i.kbo);
                }
                if eps {
                    d += 1;
                }
                (g, w.saturating_add(1), n, d, k)
            }
        };
        let id = self.terms.len() as TermId;
        self.terms.push(TermInfo { node, ground, weight, size, eps_depth, kbo });
        if let std::collections::hash_map::Entry::Vacant(e) = self.term_map.entry(h) {
            e.insert(id);
        } else {
            self.term_more.entry(h).or_default().push(id);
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
                    for (i, slot) in buf.iter_mut().enumerate().take(n) {
                        *slot = self.subst_term(self.arg(t, i), env, memo);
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
        self.epsilon_sorted(x, body, gamma, 0)
    }

    /// The same, for a variable of the given sort (see `EpsType`).
    pub fn epsilon_sorted(&mut self, x: u32, body: FId, gamma: bool, sort: u32) -> TermId {
        let mut c = Canon { x, ..Canon::default() };
        let canon = self.canon_form(body, &mut c);
        let params = c.params;
        let k = self.intern_type(canon, params.len() as u32, gamma, sort);
        let sym = self.types[k as usize].sym;
        self.app(sym, params)
    }

    /// `eps x. body` with one parameter per distinct subterm, also when
    /// `per_occurrence` is set (see the head of the module). Its critical
    /// formulas are those of `eps x. body` all the same: a type is its
    /// canonical body, and a term of the type is that body at its
    /// parameters, whether or not two of them are the same subterm.
    pub fn epsilon_shared(&mut self, x: u32, body: FId, gamma: bool) -> TermId {
        let per_occurrence = std::mem::replace(&mut self.per_occurrence, false);
        let e = self.epsilon(x, body, gamma);
        self.per_occurrence = per_occurrence;
        e
    }

    /// The type of the canonical body `canon`, made if it is new.
    fn intern_type(&mut self, canon: FId, nparams: u32, gamma: bool, sort: u32) -> u32 {
        match self.type_map.get(&(canon, sort)) {
            Some(&k) => {
                self.types[k as usize].gamma |= gamma;
                k
            }
            None => {
                let k = self.types.len() as u32;
                let sym = self.syms.len() as SymId;
                self.syms.push(Symbol {
                    name: format!("eps{}", k),
                    arity: nparams,
                    kind: SymKind::Eps(k),
                    weight: 1,
                });
                self.types.push(EpsType {
                    sym,
                    nparams,
                    body: canon,
                    gamma,
                    sort,
                    written: false,
                    raw: false,
                });
                self.type_map.insert((canon, sort), k);
                k
            }
        }
    }

    /// The name of the closed term `t`: the epsilon term `eps x. x = t` as a
    /// constant, the symbol of a type without parameters whose body
    /// `X0 = t` keeps `t` whole (see the module comment); `eq` is the
    /// equality predicate. The same `t` gives the same name. Its critical
    /// formula at `t` is `(t = t) => (name = t)`.
    pub fn closed_name(&mut self, eq: SymId, t: TermId) -> TermId {
        assert!(self.is_ground(t), "a name is for a closed term");
        debug_assert_eq!(self.find_sym("=", 2, true), Some(eq), "a name is made with equality");
        let x = self.var(0);
        let a = self.atom(eq, vec![x, t]);
        let body = self.f_atom(a);
        // no canonical body has this key: `t` is closed
        let k = self.intern_type(body, 0, true, 0);
        self.app(self.types[k as usize].sym, Vec::new())
    }

    /// The closed term that the epsilon term `e` names, if `e` is a name
    /// (`closed_name`): its type has no parameter, and its body is the
    /// equation of `X0` and a closed term, which no canonical body is.
    pub fn named(&self, e: TermId) -> Option<TermId> {
        let ty = &self.types[self.eps_type(e)? as usize];
        let FNode::Atom(a) = self.forms[ty.body as usize] else { return None };
        let info = &self.atoms[a as usize];
        match info.args[..] {
            [x, t]
                if ty.nparams == 0
                    && self.syms[info.pred as usize].name == "="
                    && self.is_var(x) == Some(0)
                    && self.is_ground(t) =>
            {
                Some(t)
            }
            _ => None,
        }
    }

    // ---- import from a copy

    fn canon_term(&mut self, t: TermId, c: &mut Canon) -> TermId {
        if self.is_var(t) == Some(c.x) {
            return self.var(0);
        }
        if !self.per_occurrence
            && let Some(&r) = c.terms.get(&t)
        {
            return r;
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
        if !self.per_occurrence
            && let Some(&r) = c.forms.get(&f)
        {
            return r;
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

    /// Does the variable `x` occur in `t`?
    pub fn has_var(&self, t: TermId, x: u32) -> bool {
        if self.terms[t as usize].size > crate::under::LARGE {
            return self.vars_dag(t).any(|v| v == x);
        }
        self.has_var_tree(t, x)
    }

    fn has_var_tree(&self, t: TermId, x: u32) -> bool {
        if self.terms[t as usize].ground {
            return false;
        }
        match &self.terms[t as usize].node {
            TermNode::Var(v) => *v == x,
            TermNode::App(_, args) => args.iter().any(|&a| self.has_var_tree(a, x)),
        }
    }

    /// The variables of `t`, each shared subterm visited once and without
    /// recursion, for a term that may be too large to walk as a tree
    /// (above `crate::under::LARGE`). A variable may come more than once,
    /// in no particular order.
    fn vars_dag(&self, t: TermId) -> impl Iterator<Item = u32> + '_ {
        let mut seen = rustc_hash::FxHashSet::default();
        let mut todo = vec![t];
        std::iter::from_fn(move || {
            while let Some(x) = todo.pop() {
                let info = &self.terms[x as usize];
                if info.ground {
                    continue;
                }
                match &info.node {
                    TermNode::Var(v) => return Some(*v),
                    TermNode::App(_, args) => {
                        if seen.insert(x) {
                            todo.extend(args.iter().copied());
                        }
                    }
                }
            }
            None
        })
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
            // weights grow strictly from a subterm to the term, unless both
            // saturated
            let w = self.terms[x as usize].weight;
            if (w <= wn && w != crate::order::SATURATED) || !seen.insert(x) {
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
        if self.terms[t as usize].size > crate::under::LARGE {
            return self.vars_dag(t).for_each(|v| *n = (*n).max(v + 1));
        }
        self.max_var_tree(t, n)
    }

    fn max_var_tree(&self, t: TermId, n: &mut u32) {
        if self.terms[t as usize].ground {
            return;
        }
        match &self.terms[t as usize].node {
            TermNode::Var(v) => *n = (*n).max(*v + 1),
            TermNode::App(_, args) => args.iter().for_each(|&a| self.max_var_tree(a, n)),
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
            if v == 0 { Some(x0) } else { args.get(v as usize - 1).copied() }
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
    fn shared_parameters_on_request() {
        let (mut st, _, a) = setup();
        st.per_occurrence = true;
        let r = st.sym("r", 3, true);
        let (x, y) = (st.var(100), st.var(200));
        // eps x. r(x, a, a): one parameter per occurrence, or one
        let raa = st.atom(r, vec![x, a, a]);
        let body = st.f_atom(raa);
        let each = st.epsilon(100, body, true);
        let shared = st.epsilon_shared(100, body, true);
        assert!(st.per_occurrence);
        assert_eq!((st.args(each).to_vec(), st.args(shared).to_vec()), (vec![a, a], vec![a]));
        assert_ne!(st.eps_type(each), st.eps_type(shared));
        // both are eps x. r(x, a, a): the same critical formulas, but for
        // the term itself
        let (b0, b1) = (st.instantiate_body(each, y), st.instantiate_body(shared, y));
        let rya = st.atom(r, vec![y, a, a]);
        let rya = st.f_atom(rya);
        assert_eq!((b0, b1), (rya, rya));
        // a body whose parameters are all different has one type
        let b = st.sym("b", 0, false);
        let b = st.app(b, vec![]);
        let rab = st.atom(r, vec![x, a, b]);
        let body = st.f_atom(rab);
        assert_eq!(st.epsilon(100, body, true), st.epsilon_shared(100, body, true));
    }

    #[test]
    fn has_subterm_looks_inside_saturated_weights() {
        let (mut st, _, a) = setup();
        let (b, g, f) = (st.sym("b", 0, false), st.sym("g", 2, false), st.sym("f", 1, false));
        let b = st.app(b, vec![]);
        // d = g(d', d') 32 times from a: the weights of d and f(d) saturate
        let d = (0..32).fold(a, |d, _| st.app(g, vec![d, d]));
        let fd = st.app(f, vec![d]);
        let sat = crate::order::SATURATED;
        assert_eq!((st.terms[d as usize].weight, st.terms[fd as usize].weight), (sat, sat));
        assert!(st.has_subterm(fd, d));
        assert!(st.has_subterm(fd, a));
        assert!(!st.has_subterm(d, fd));
        assert!(!st.has_subterm(fd, b));
    }

    /// On random shared terms, the walks of the dags find the variables
    /// that the walks of the trees find.
    #[test]
    fn dag_walks_agree_with_trees() {
        let mut st = Store::new();
        let terms = crate::under::tests::shared_terms(&mut st, 0x9e3779b97f4a7c15, 300, 4000);
        for (i, &t) in terms.iter().enumerate() {
            for x in 0..5 {
                assert_eq!(st.has_var_tree(t, x), st.vars_dag(t).any(|v| v == x));
            }
            let (mut tree, mut dag) = (i as u32 % 3, i as u32 % 3);
            st.max_var_tree(t, &mut tree);
            st.vars_dag(t).for_each(|v| dag = dag.max(v + 1));
            assert_eq!(tree, dag);
        }
    }

    /// `f(a)`, the equality predicate, and the canonical `eps x. x = f(a)`.
    fn named_setup(st: &mut Store, a: TermId) -> (TermId, SymId, TermId) {
        let f = st.sym("f", 1, false);
        let fa = st.app(f, vec![a]);
        let eq = st.sym("=", 2, true);
        let x = st.var(100);
        let xfa = st.atom(eq, vec![x, fa]);
        let body = st.f_atom(xfa);
        let canonical = st.epsilon(100, body, true);
        (fa, eq, canonical)
    }

    #[test]
    fn a_name_is_a_constant_whose_critical_formula_defines_it() {
        let (mut st, _, a) = setup();
        let (fa, eq, _) = named_setup(&mut st, a);
        let e = st.closed_name(eq, fa);
        assert!(st.is_ground(e) && st.args(e).is_empty());
        assert_eq!(st.named(e), Some(fa));
        // (f(a) = f(a)) => (e = f(a))
        let c = st.critical(e, fa);
        let tt = st.atom(eq, vec![fa, fa]);
        let et = st.atom(eq, vec![e, fa]);
        let (tt, et) = (st.f_atom(tt), st.f_atom(et));
        assert_eq!(c, st.f_imp(tt, et));
        // at another witness: (a = f(a)) => (e = f(a))
        let c = st.critical(e, a);
        let at = st.atom(eq, vec![a, fa]);
        let at = st.f_atom(at);
        assert_eq!(c, st.f_imp(at, et));
    }

    #[test]
    fn a_term_has_one_name() {
        let (mut st, _, a) = setup();
        let (fa, eq, _) = named_setup(&mut st, a);
        let e = st.closed_name(eq, fa);
        let types = st.types.len();
        assert_eq!(st.closed_name(eq, fa), e);
        assert_eq!(st.types.len(), types);
        // another term, another name; a name may be named
        let e2 = st.closed_name(eq, a);
        let e3 = st.closed_name(eq, e);
        assert!(e2 != e && e3 != e && e3 != e2);
        assert_eq!((st.named(e2), st.named(e3)), (Some(a), Some(e)));
    }

    #[test]
    fn a_name_is_not_a_canonical_type() {
        let (mut st, p, a) = setup();
        let (fa, eq, canonical) = named_setup(&mut st, a);
        // the canonical term has f(a) as its argument: eps_k(f(a))
        assert_eq!(st.args(canonical), [fa]);
        let e = st.closed_name(eq, fa);
        let (k, n) = (st.eps_type(canonical).unwrap(), st.eps_type(e).unwrap());
        assert!(e != canonical && k != n);
        assert_eq!((st.types[k as usize].nparams, st.types[n as usize].nparams), (1, 0));
        assert_eq!(st.named(canonical), None);
        // the canonical term is the same after the name is made
        let x = st.var(7);
        let xfa = st.atom(eq, vec![x, fa]);
        let body = st.f_atom(xfa);
        assert_eq!(st.epsilon(7, body, true), canonical);
        // the body of a name keeps its term, epsilon terms included, and
        // the name is closed; a canonical body has only variables there
        let x = st.var(100);
        let px = p_of(&mut st, p, x);
        let ex = st.epsilon(100, px, true);
        let g = st.sym("g", 2, false);
        let t = st.app(g, vec![ex, canonical]);
        let name = st.closed_name(eq, t);
        assert!(st.is_ground(name) && st.args(name).is_empty());
        assert_eq!(st.named(name), Some(t));
        // no other epsilon term is a name
        assert_eq!(st.named(ex), None);
        let xx = st.atom(eq, vec![x, x]);
        let body = st.f_atom(xx);
        let exx = st.epsilon(100, body, true);
        assert_eq!((st.args(exx).len(), st.named(exx)), (0, None));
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
