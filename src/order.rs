//! A Knuth-Bendix order on terms, atoms and literals, for ordered resolution
//! and superposition.
//!
//! Every symbol and variable weighs 1, except a function symbol that an
//! input equation defines (`crate::tptp::definition_weights`), which weighs
//! enough for the definition to rewrite it away; the precedence orders
//! symbols by arity, then by id. Epsilon terms are applications of their
//! type symbols, like any other function. Literals compare by their atoms, and a negative
//! literal is above the positive literal of the same atom. With native
//! equality, an equation compares as the multiset of its sides.
//!
//! A strategy may weigh its symbols otherwise (`Settings`), in its own
//! copy of the store. Every weight stays at least 1, the weight of a
//! variable, so the order stays a simplification order whatever the
//! precedence: rewriting by it terminates.

use crate::clausify::Lit;
use crate::problem::{Problem, Using};
use crate::store::{AtomId, FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use crate::strategy::setting;
use crate::tptp;

/// Add `d` to the count of every variable occurrence of `t`.
fn count_vars(st: &Store, t: TermId, d: i32, cnt: &mut Vec<(u32, i32)>) {
    if st.terms[t as usize].ground {
        return;
    }
    match &st.terms[t as usize].node {
        TermNode::Var(v) => match cnt.iter_mut().find(|x| x.0 == *v) {
            Some(x) => x.1 += d,
            None => cnt.push((*v, d)),
        },
        TermNode::App(_, args) => {
            for &a in args.iter() {
                count_vars(st, a, d, cnt);
            }
        }
    }
}

fn prec_gt(st: &Store, f: u32, g: u32) -> bool {
    let (af, ag) = (st.syms[f as usize].arity, st.syms[g as usize].arity);
    (af, f) > (ag, g)
}

fn size(st: &Store, t: TermId) -> u32 {
    st.terms[t as usize].kbo
}

/// The weight of an atom: that of its predicate and of its arguments.
fn atom_size(st: &Store, a: AtomId) -> u32 {
    let x = &st.atoms[a as usize];
    x.args.iter().fold(st.syms[x.pred as usize].weight, |w, &t| w.saturating_add(size(st, t)))
}

/// Does every variable occur at least as often in `xs` as in `ys`?
fn covers(st: &Store, xs: &[TermId], ys: &[TermId]) -> bool {
    if ys.iter().all(|&t| st.is_ground(t)) {
        return true;
    }
    let mut cnt = Vec::new();
    xs.iter().for_each(|&t| count_vars(st, t, 1, &mut cnt));
    ys.iter().for_each(|&t| count_vars(st, t, -1, &mut cnt));
    cnt.iter().all(|x| x.1 >= 0)
}

/// `s > t` in the order on terms.
pub fn term_gt(st: &Store, s: TermId, t: TermId) -> bool {
    if s == t || size(st, s) < size(st, t) || !covers(st, &[s], &[t]) {
        return false;
    }
    if size(st, s) > size(st, t) {
        return true;
    }
    match (&st.terms[s as usize].node, &st.terms[t as usize].node) {
        (TermNode::App(f, xs), TermNode::App(g, ys)) => {
            if f != g {
                return prec_gt(st, *f, *g);
            }
            match xs.iter().zip(ys.iter()).find(|(x, y)| x != y) {
                Some((&x, &y)) => term_gt(st, x, y),
                None => false,
            }
        }
        _ => false,
    }
}

/// `a > b` in the order on atoms.
pub fn atom_gt(st: &Store, a: AtomId, b: AtomId) -> bool {
    if a == b {
        return false;
    }
    let (x, y) = (&st.atoms[a as usize], &st.atoms[b as usize]);
    if !covers(st, &x.args, &y.args) {
        return false;
    }
    let (wx, wy) = (atom_size(st, a), atom_size(st, b));
    if wx != wy {
        return wx > wy;
    }
    if x.pred != y.pred {
        return prec_gt(st, x.pred, y.pred);
    }
    match x.args.iter().zip(y.args.iter()).find(|(s, t)| s != t) {
        Some((&s, &t)) => term_gt(st, s, t),
        None => false,
    }
}

/// A member of the multiset that a literal compares as.
#[derive(Clone, Copy, PartialEq)]
enum Member {
    Term(TermId),
    Atom(AtomId),
}

fn member_gt(st: &Store, x: Member, y: Member) -> bool {
    match (x, y) {
        (Member::Term(s), Member::Term(t)) => term_gt(st, s, t),
        (Member::Atom(a), Member::Atom(b)) => atom_gt(st, a, b),
        // an atom as a term whose symbol is above every function
        (Member::Atom(a), Member::Term(t)) => {
            let args = &st.atoms[a as usize].args;
            covers(st, args, &[t]) && atom_size(st, a) >= size(st, t)
        }
        (Member::Term(t), Member::Atom(a)) => {
            let args = &st.atoms[a as usize].args;
            covers(st, &[t], args) && size(st, t) > atom_size(st, a)
        }
    }
}

/// `x > y` on literals (`true` positive): by atom, and the negative literal
/// above the positive one of the same atom; `eq` is the equality predicate,
/// if equations compare by their sides.
pub fn lit_gt(st: &Store, eq: Option<SymId>, x: Lit, y: Lit) -> bool {
    if x.0 == y.0 {
        return !x.1 && y.1;
    }
    let is_eq = |l: Lit| Some(st.atoms[l.0 as usize].pred) == eq;
    if !is_eq(x) && !is_eq(y) {
        return atom_gt(st, x.0, y.0);
    }
    let members = |l: Lit| -> Vec<Member> {
        let mut m = if is_eq(l) {
            st.atoms[l.0 as usize].args.iter().map(|&t| Member::Term(t)).collect()
        } else {
            vec![Member::Atom(l.0)]
        };
        if !l.1 {
            m.extend_from_within(..);
        }
        m
    };
    let (mut xs, mut ys) = (members(x), members(y));
    xs.retain(|&m| match ys.iter().position(|&n| n == m) {
        Some(i) => {
            ys.remove(i);
            false
        }
        None => true,
    });
    !xs.is_empty() && ys.iter().all(|&n| xs.iter().any(|&m| member_gt(st, m, n)))
}

/// Is literal `i` of `lits` maximal (no literal above it)?
pub fn maximal(st: &Store, eq: Option<SymId>, lits: &[Lit], i: usize) -> bool {
    lits.iter().enumerate().all(|(j, &l)| j == i || !lit_gt(st, eq, l, lits[i]))
}

/// How a strategy weighs its symbols: by default every symbol weighs 1,
/// and the symbols that an input equation defines more.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
enum Scheme {
    #[default]
    One,
    /// A symbol weighs 1 plus the square of its arity (`kw=arity2`). (1
    /// plus its arity would make the weight of a term twice its size
    /// minus 1, which orders terms as the default does.)
    Arity2,
    /// The fewer its occurrences in the inputs, the heavier (`kw=rare`).
    Rare,
    /// The more its occurrences, the heavier (`kw=common`).
    Common,
}

const SCHEMES: [(Scheme, &str); 3] =
    [(Scheme::Arity2, "arity2"), (Scheme::Rare, "rare"), (Scheme::Common, "common")];

/// The order on terms of a strategy, as its settings give it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Settings {
    scheme: Scheme,
    /// The weight of the constants of the input (`kwcN`), 0 if the scheme
    /// gives it.
    constants: u32,
    /// The weight of the epsilon symbols (`kweN`), 0 if the scheme gives
    /// it.
    epsilons: u32,
}

impl Settings {
    /// Read one setting; false if it is not one of the order.
    pub fn set(&mut self, s: &str) -> bool {
        if let Some(name) = s.strip_prefix("kw=") {
            match SCHEMES.iter().find(|x| x.1 == name) {
                Some(x) => self.scheme = x.0,
                None => return false,
            }
            return true;
        }
        match setting(s) {
            ("kwc", Some(n)) if n > 0 => self.constants = n,
            ("kwe", Some(n)) if n > 0 => self.epsilons = n,
            _ => return false,
        }
        true
    }

    /// The settings that differ from the default, as `set` reads them.
    pub fn settings(&self) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(x) = SCHEMES.iter().find(|x| x.0 == self.scheme) {
            out.push(format!("kw={}", x.1));
        }
        if self.constants > 0 {
            out.push(format!("kwc{}", self.constants));
        }
        if self.epsilons > 0 {
            out.push(format!("kwe{}", self.epsilons));
        }
        out
    }

    /// Give the symbols of `st`, a strategy's own store, the weights of
    /// these settings, from the input formulas that the strategy uses.
    /// With `definitions`, a symbol that an input equation defines weighs
    /// enough for the definition to rewrite it away, as by default.
    /// Nothing changes with the default settings. Symbols made later weigh
    /// 1.
    pub fn apply(&self, st: &mut Store, problem: &Problem, using: &Using, definitions: bool) {
        if self.scheme == Scheme::One && self.constants == 0 && self.epsilons == 0 {
            return;
        }
        let used = problem.inputs.iter().zip(&using.left_out).filter(|x| !x.1).map(|x| x.0.form);
        let occ = occurrences(st, used);
        let log = |n: u64| n.max(1).ilog2();
        let most = log(occ.iter().copied().max().unwrap_or(1));
        let mut w: Vec<u32> = st
            .syms
            .iter()
            .enumerate()
            .map(|(f, s)| match (s.kind, self.scheme) {
                (SymKind::Eps(_), _) if self.epsilons > 0 => self.epsilons,
                (SymKind::Func, _) if s.arity == 0 && self.constants > 0 => self.constants,
                (_, Scheme::One) => 1,
                (_, Scheme::Arity2) => s.arity.saturating_mul(s.arity).saturating_add(1),
                (_, Scheme::Rare) => 1 + most - log(occ[f]),
                (_, Scheme::Common) => 1 + log(occ[f]),
            })
            .collect();
        st.def_weights.clear();
        if definitions {
            let base = |name: &str, n: u32| st.sym_id(name, n, false).map_or(1, |f| w[f as usize]);
            let defined = tptp::definition_weights(&problem.statements, &base);
            for (&(ref name, n), &x) in &defined {
                if let Some(f) = st.sym_id(name, n, false) {
                    w[f as usize] = x;
                }
            }
            st.def_weights = defined;
        }
        st.set_weights(&w);
    }
}

/// Per symbol, its occurrences in the formulas `roots`, as trees: a term
/// that the store shares counts at each of its places. An epsilon term
/// that may need critical formulas stands for a variable of the clauses
/// and counts nothing. Linear in the store, whose formulas, atoms and
/// terms come after their parts.
fn occurrences(st: &Store, roots: impl Iterator<Item = FId>) -> Vec<u64> {
    let mut forms = vec![0u64; st.forms.len()];
    for f in roots {
        forms[f as usize] += 1;
    }
    let mut atoms = vec![0u64; st.atoms.len()];
    let mut terms = vec![0u64; st.terms.len()];
    let add = |v: &mut Vec<u64>, i: u32, m: u64| v[i as usize] = v[i as usize].saturating_add(m);
    for f in (0..forms.len()).rev() {
        let m = forms[f];
        if m == 0 {
            continue;
        }
        match &st.forms[f] {
            FNode::True | FNode::False => {}
            FNode::Atom(a) => add(&mut atoms, *a, m),
            FNode::Not(a) => add(&mut forms, *a, m),
            FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| add(&mut forms, x, m)),
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                add(&mut forms, *a, m);
                add(&mut forms, *b, m);
            }
        }
    }
    let mut occ = vec![0u64; st.syms.len()];
    for (a, &m) in atoms.iter().enumerate().filter(|x| *x.1 > 0) {
        let x = &st.atoms[a];
        add(&mut occ, x.pred, m);
        x.args.iter().for_each(|&t| add(&mut terms, t, m));
    }
    for t in (0..terms.len()).rev() {
        let m = terms[t];
        if m == 0 || st.needs_instances(t as TermId) {
            continue;
        }
        if let TermNode::App(f, args) = &st.terms[t].node {
            add(&mut occ, *f, m);
            args.iter().for_each(|&a| add(&mut terms, a, m));
        }
    }
    occ
}
