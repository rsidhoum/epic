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
//! A strategy may weigh and order its symbols otherwise (`Settings`), in
//! its own copy of the store. Every weight stays at least 1, the weight of
//! a variable, so the order stays a simplification order whatever the
//! precedence: rewriting by it terminates.
//!
//! The weight of a term is a `u32` that saturates: a term that weighs
//! `u32::MAX` may truly weigh more. Two such terms (or atoms) are never
//! above each other, as their true weights are unknown. Every answer
//! "greater" is then also that of the order with exact weights, and
//! rewriting still terminates.
//!
//! A strategy may also take the lexicographic path order (LPO) instead,
//! with its precedence (`lpo`): the weights then play no part. It is a
//! simplification order too, for any total precedence.

use crate::clausify::Lit;
use crate::features::Features;
use crate::problem::{Problem, Using};
use crate::store::{AtomId, FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use crate::strategy::setting;
use crate::tptp;
use crate::under::{LARGE, vars_of};
use rustc_hash::FxHashMap;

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
    if let Some(p) = &st.precedence {
        return p.key(st, f) > p.key(st, g);
    }
    let (af, ag) = (st.syms[f as usize].arity, st.syms[g as usize].arity);
    (af, f) > (ag, g)
}

fn size(st: &Store, t: TermId) -> u32 {
    st.terms[t as usize].kbo
}

/// The value at which the weights and sizes of terms and atoms saturate
/// (`crate::store::TermInfo`): a term that weighs it may truly weigh more.
pub const SATURATED: u32 = u32::MAX;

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
    if xs.iter().chain(ys).fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size)) > dag_above() {
        return covers_dag(st, xs, ys);
    }
    let mut cnt = Vec::new();
    xs.iter().for_each(|&t| count_vars(st, t, 1, &mut cnt));
    ys.iter().for_each(|&t| count_vars(st, t, -1, &mut cnt));
    cnt.iter().all(|x| x.1 >= 0)
}

/// `covers` for terms large as trees, which may be small dags: the
/// occurrences counted on the dag (`var_counts`), exactly. A count of `ys`
/// that saturates is not known to be covered.
#[cold]
#[inline(never)]
fn covers_dag(st: &Store, xs: &[TermId], ys: &[TermId]) -> bool {
    let x = var_counts(st, xs);
    let covered = |&(v, n): &(u32, u64)| n < u64::MAX && x.iter().any(|&(w, m)| w == v && m >= n);
    var_counts(st, ys).iter().all(covered)
}

/// The size as trees above which `covers` counts on the dag.
#[cfg(not(test))]
fn dag_above() -> u32 {
    LARGE
}

/// In the tests, `LARGE` unless a test sets another.
#[cfg(test)]
fn dag_above() -> u32 {
    tests::DAG_ABOVE.get()
}

/// The occurrences of each variable in the trees of `ts`, counted on the
/// dag (saturating at `u64::MAX`), in no particular order. The number of
/// places of a subterm in the trees is the sum of those of its parents,
/// once per argument where it is, and its parents were all made after it:
/// so the counts go down the subterms in the reverse order of the store.
pub(crate) fn var_counts(st: &Store, ts: &[TermId]) -> Vec<(u32, u64)> {
    // the subterms with variables, each with its places
    let mut places: FxHashMap<TermId, u64> = FxHashMap::default();
    let mut stack: Vec<TermId> = ts.iter().copied().filter(|&t| !st.is_ground(t)).collect();
    while let Some(t) = stack.pop() {
        if places.insert(t, 0).is_none()
            && let TermNode::App(_, args) = &st.terms[t as usize].node
        {
            stack.extend(args.iter().copied().filter(|&a| !st.is_ground(a)));
        }
    }
    for &t in ts.iter().filter(|&&t| !st.is_ground(t)) {
        places.entry(t).and_modify(|n| *n = n.saturating_add(1));
    }
    let mut order: Vec<TermId> = places.keys().copied().collect();
    order.sort_unstable_by(|a, b| b.cmp(a));
    let mut out = Vec::new();
    for t in order {
        let n = places[&t];
        match &st.terms[t as usize].node {
            TermNode::Var(v) => out.push((*v, n)),
            TermNode::App(_, args) => {
                for &a in args.iter().filter(|&&a| !st.is_ground(a)) {
                    places.entry(a).and_modify(|m| *m = m.saturating_add(n));
                }
            }
        }
    }
    out
}

/// `s > t` in the order on terms.
pub fn term_gt(st: &Store, s: TermId, t: TermId) -> bool {
    if st.lpo {
        return Lpo { st, memo: FxHashMap::default() }.gt(s, t);
    }
    if s == t || size(st, s) < size(st, t) || !covers(st, &[s], &[t]) {
        return false;
    }
    if size(st, s) > size(st, t) {
        return true;
    }
    // both may weigh more: s may be lighter than t, even a part of it
    if size(st, s) == SATURATED {
        return false;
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

/// The lexicographic path order: `s > t` if an argument of `s` is `t` or
/// above it; or if `s` is above every argument of `t` and its symbol is
/// above that of `t`, or both have the same symbol and the arguments of
/// `s` are above those of `t` in lexicographic order. A variable is below
/// every other term that has it. Terms are shared, and their trees may be
/// much larger than the store has of them: the answers for pairs of
/// subterms are kept, so that each pair is compared once.
struct Lpo<'a> {
    st: &'a Store,
    memo: FxHashMap<(TermId, TermId), bool>,
}

impl Lpo<'_> {
    fn gt(&mut self, s: TermId, t: TermId) -> bool {
        let st = self.st;
        if s == t {
            return false;
        }
        let (TermNode::App(f, xs), TermNode::App(g, ys)) =
            (&st.terms[s as usize].node, &st.terms[t as usize].node)
        else {
            return st.is_var(t).is_some_and(|v| st.has_var(s, v));
        };
        if let Some(&r) = self.memo.get(&(s, t)) {
            return r;
        }
        let r = if f == g {
            // the first argument that differs decides; those before it are
            // below s, and none of them nor it is t or above it
            let i = xs.iter().zip(ys.iter()).position(|(x, y)| x != y).unwrap_or(xs.len());
            if i < xs.len() && self.gt(xs[i], ys[i]) {
                ys[i + 1..].iter().all(|&y| self.gt(s, y))
            } else {
                xs.iter().skip(i + 1).any(|&x| x == t || self.gt(x, t))
            }
        } else if prec_gt(st, *f, *g) {
            // an argument of s at or above t would make s above all of t's
            ys.iter().all(|&y| self.gt(s, y))
        } else {
            xs.iter().any(|&x| x == t || self.gt(x, t))
        };
        self.memo.insert((s, t), r);
        r
    }
}

/// Does every variable of `t` occur in `args`?
fn vars_within(st: &Store, args: &[TermId], t: TermId) -> bool {
    let mut vs = Vec::new();
    vars_of(st, t, &mut vs);
    vs.iter().all(|&v| args.iter().any(|&a| st.has_var(a, v)))
}

/// `a > b` in the order on atoms.
pub fn atom_gt(st: &Store, a: AtomId, b: AtomId) -> bool {
    if a == b {
        return false;
    }
    let (x, y) = (&st.atoms[a as usize], &st.atoms[b as usize]);
    if st.lpo {
        // as Vampire's: by predicate, then the arguments in lexicographic
        // order (an atom is never inside another)
        if x.pred != y.pred {
            return prec_gt(st, x.pred, y.pred);
        }
        return match x.args.iter().zip(y.args.iter()).find(|(s, t)| s != t) {
            Some((&s, &t)) => term_gt(st, s, t),
            None => false,
        };
    }
    // lighter, or both may weigh more: not above, whatever the variables
    let (wx, wy) = (atom_size(st, a), atom_size(st, b));
    if wx < wy || wx == SATURATED && wy == SATURATED {
        return false;
    }
    if !covers(st, &x.args, &y.args) {
        return false;
    }
    if wx > wy {
        return true;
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
        // an atom as a term whose symbol is above every function: in the
        // LPO, above every term whose variables it has, below none
        (Member::Atom(a), Member::Term(t)) if st.lpo => vars_within(st, &st.atoms[a as usize].args, t),
        (Member::Term(_), Member::Atom(_)) if st.lpo => false,
        (Member::Atom(a), Member::Term(t)) => {
            let args = &st.atoms[a as usize].args;
            // not if both may weigh more
            atom_size(st, a) >= size(st, t) && size(st, t) != SATURATED && covers(st, args, &[t])
        }
        (Member::Term(t), Member::Atom(a)) => {
            let args = &st.atoms[a as usize].args;
            size(st, t) > atom_size(st, a) && covers(st, &[t], args)
        }
    }
}

/// How literals compare, as Vampire's literal_comparison_mode (`eres:lcm=`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Literals {
    /// By their atoms (the default).
    #[default]
    Standard,
    /// By the precedence of their predicates first, equations below every
    /// other literal; of one predicate, by their atoms.
    Predicate,
    /// As `Predicate`, but of one predicate other than equality the
    /// positive literals are above the negative ones, and these compare
    /// in the reverse order of their atoms. Not complete: the negative
    /// literals have infinite descending chains, ~p(a) above ~p(f(a))
    /// above ~p(f(f(a))) ... A positive literal is also above its own
    /// complement, which keeps the order transitive (Vampire keeps the
    /// negative one above, and its order has cycles).
    Reverse,
}

/// The modes of `eres:lcm=` with their names.
pub const LITERALS: [(Literals, &str); 3] =
    [(Literals::Standard, "standard"), (Literals::Predicate, "predicate"), (Literals::Reverse, "reverse")];

/// `x > y` by predicate as the literal comparison mode orders literals,
/// if that decides.
fn by_predicate(st: &Store, eq: Option<SymId>, x: Lit, y: Lit) -> Option<bool> {
    let (p, q) = (st.atoms[x.0 as usize].pred, st.atoms[y.0 as usize].pred);
    if p != q {
        return Some(match (Some(p) == eq, Some(q) == eq) {
            (true, _) => false,
            (_, true) => true,
            _ => prec_gt(st, p, q),
        });
    }
    if st.literals != Literals::Reverse || Some(p) == eq {
        return None;
    }
    Some(match (x.1, y.1) {
        (true, true) => atom_gt(st, x.0, y.0),
        (false, false) => atom_gt(st, y.0, x.0),
        (sx, _) => sx,
    })
}

/// `x > y` on literals (`true` positive): by atom, and the negative literal
/// above the positive one of the same atom; `eq` is the equality predicate,
/// if equations compare by their sides. The literal comparison mode of the
/// strategy (`Store::literals`) may compare by predicate first.
pub fn lit_gt(st: &Store, eq: Option<SymId>, x: Lit, y: Lit) -> bool {
    if st.literals != Literals::Standard
        && let Some(gt) = by_predicate(st, eq, x, y)
    {
        return gt;
    }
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

/// How a strategy orders its symbols before it moves classes of them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
enum Base {
    /// By arity, then in the order they were made (the default).
    #[default]
    Arity,
    /// By arity reversed, then in the order they were made.
    RevArity,
    /// The fewer occurrences in the inputs, the greater; then by arity.
    Rare,
    /// The more occurrences, the greater; then by arity.
    Common,
    /// In the order they were made, which is the order in which the
    /// translation meets them: the first is the least.
    Occ,
    /// The reverse.
    RevOcc,
}

const BASES: [(Base, &str); 6] = [
    (Base::Arity, "arity"),
    (Base::RevArity, "revarity"),
    (Base::Rare, "rare"),
    (Base::Common, "common"),
    (Base::Occ, "occ"),
    (Base::RevOcc, "revocc"),
];

/// A class of symbols that a precedence may move above or below the
/// others.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Class {
    /// The symbols of the goal formulas.
    Goal,
    /// The epsilon symbols: those that εpic introduces.
    Eps,
    /// The constants of the input.
    Const,
}

const CLASSES: [(Class, &str); 3] = [(Class::Goal, "goal"), (Class::Eps, "eps"), (Class::Const, "const")];

/// The classes that a precedence moves, the strongest move first: above
/// the others (`true`) or below.
type Moves = [Option<(Class, bool)>; 3];

/// The precedence of a strategy, when it sets one: a key per symbol, the
/// greater key for the greater symbol. A symbol made after it is above the
/// others of its classes, in the order of the symbols made after.
#[derive(Clone)]
pub struct Precedence {
    /// The key of every symbol made before it.
    keys: Vec<u64>,
    moves: Moves,
}

impl Precedence {
    fn key(&self, st: &Store, f: SymId) -> u64 {
        match self.keys.get(f as usize) {
            Some(&k) => k,
            None => classes(st, &self.moves, f, false) << 32 | f as u64,
        }
    }
}

/// Does a move move this class?
fn moves_class(moves: &Moves, class: Class) -> bool {
    moves.iter().flatten().any(|m| m.0 == class)
}

/// One bit per move, the first move highest: 1 if the move puts `f` above
/// the symbols it does not move. `goal`: is `f` a symbol of the goal?
fn classes(st: &Store, moves: &Moves, f: SymId, goal: bool) -> u64 {
    let s = &st.syms[f as usize];
    moves.iter().flatten().fold(0, |bits, &(class, up)| {
        let member = match class {
            Class::Goal => goal,
            Class::Eps => matches!(s.kind, SymKind::Eps(_)),
            Class::Const => s.kind == SymKind::Func && s.arity == 0,
        };
        bits << 1 | (member == up) as u64
    })
}

/// The largest weight that `kwcN` and `kweN` may give a symbol. The weight
/// of a term is a `u32` that saturates, and two terms that both weigh
/// `u32::MAX` are not ordered: with much heavier symbols, many terms would
/// reach it early and the order would leave them unordered. Rewriting
/// terminates whatever the weights: it does not rest on this bound.
const MAX_SYMBOL_WEIGHT: u32 = 1 << 16;

/// The order on terms of a strategy, as its settings give it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Settings {
    /// The lexicographic path order instead of the Knuth-Bendix order
    /// (`lpo`).
    lpo: bool,
    /// The weights and the precedence that `kw=` and `prec=` do not set
    /// are chosen from the class of the problem (`ord=auto`).
    auto: bool,
    scheme: Scheme,
    /// `kw=` was given: `ord=auto` does not choose the scheme.
    scheme_given: bool,
    /// The weight of the constants of the input (`kwcN`), 0 if the scheme
    /// gives it.
    constants: u32,
    /// The weight of the epsilon symbols (`kweN`), 0 if the scheme gives
    /// it.
    epsilons: u32,
    /// The precedence (`prec=rare+goal-eps`).
    base: Base,
    moves: Moves,
    /// `prec=` was given: `ord=auto` does not choose the precedence, even
    /// if it is the default one (`prec=arity`).
    precedence_given: bool,
}

impl Settings {
    /// Read one setting; false if it is not one of the order.
    pub fn set(&mut self, s: &str) -> bool {
        if s == "lpo" {
            self.lpo = true;
            return true;
        }
        if s == "ord=auto" {
            self.auto = true;
            return true;
        }
        if let Some(text) = s.strip_prefix("prec=") {
            return self.set_precedence(text);
        }
        if let Some(name) = s.strip_prefix("kw=") {
            match SCHEMES.iter().find(|x| x.1 == name) {
                Some(x) => (self.scheme, self.scheme_given) = (x.0, true),
                None => return false,
            }
            return true;
        }
        match setting(s) {
            ("kwc", Some(n)) if (1..=MAX_SYMBOL_WEIGHT).contains(&n) => self.constants = n,
            ("kwe", Some(n)) if (1..=MAX_SYMBOL_WEIGHT).contains(&n) => self.epsilons = n,
            _ => return false,
        }
        true
    }

    /// Read `BASE+CLASS-CLASS...`: each class once at most.
    fn set_precedence(&mut self, text: &str) -> bool {
        let end = text.find(['+', '-']).unwrap_or(text.len());
        let Some(&(base, _)) = BASES.iter().find(|x| x.1 == &text[..end]) else { return false };
        let mut moves: Moves = [None; 3];
        let mut rest = &text[end..];
        for k in 0..moves.len() {
            let Some(sign) = rest.chars().next() else { break };
            rest = &rest[1..];
            let end = rest.find(['+', '-']).unwrap_or(rest.len());
            let Some(&(class, _)) = CLASSES.iter().find(|x| x.1 == &rest[..end]) else { return false };
            if moves_class(&moves, class) {
                return false;
            }
            moves[k] = Some((class, sign == '+'));
            rest = &rest[end..];
        }
        if !rest.is_empty() {
            return false;
        }
        (self.base, self.moves, self.precedence_given) = (base, moves, true);
        true
    }

    /// Does it set a precedence other than the default?
    fn has_precedence(&self) -> bool {
        self.base != Base::Arity || self.moves[0].is_some()
    }

    /// Does it weigh symbols otherwise than by default?
    fn has_weights(&self) -> bool {
        self.scheme != Scheme::One || self.constants > 0 || self.epsilons > 0
    }

    /// The settings that differ from the default, as `set` reads them;
    /// with `ord=auto`, also a `prec=` given that is the default, since
    /// it stops the precedence from being chosen.
    pub fn settings(&self) -> Vec<String> {
        let mut out = Vec::new();
        if self.lpo {
            out.push("lpo".to_string());
        }
        if self.auto {
            out.push("ord=auto".to_string());
        }
        if let Some(x) = SCHEMES.iter().find(|x| x.0 == self.scheme) {
            out.push(format!("kw={}", x.1));
        }
        if self.constants > 0 {
            out.push(format!("kwc{}", self.constants));
        }
        if self.epsilons > 0 {
            out.push(format!("kwe{}", self.epsilons));
        }
        if self.has_precedence() || (self.auto && self.precedence_given) {
            let name = |b: Base| BASES.iter().find(|x| x.0 == b).map_or("", |x| x.1);
            let mut text = format!("prec={}", name(self.base));
            for &(class, up) in self.moves.iter().flatten() {
                let c = CLASSES.iter().find(|x| x.0 == class).map_or("", |x| x.1);
                text.push(if up { '+' } else { '-' });
                text.push_str(c);
            }
            out.push(text);
        }
        out
    }

    /// With `ord=auto`, the settings with the weights and the precedence
    /// that the rules give for a problem of this class (`Features::class`),
    /// where the strategy does not give `kw=` or `prec=` itself; `kwcN`
    /// and `kweN` still let the scheme be chosen, as they only weigh some
    /// symbols. For unit equality (first-order, unit axioms, a unit goal
    /// or none, every atom an equation), rare symbols weigh more and are
    /// greater (`kw=rare`, `prec=rare`), as E's automatic mode takes
    /// inverse frequency weights and precedence there; for the other
    /// first-order problems with equality and function symbols, rare
    /// symbols weigh more; else the default order. Without equality the
    /// order matters little (with the default selection, only in clauses
    /// without negative literals), and `prec=rare` made problems without
    /// functions much harder. With `lpo`, no weights are chosen: they
    /// play no part.
    fn chosen(&self, class: &str) -> Settings {
        let c: Vec<char> = class.chars().collect();
        let first_order = c.first() == Some(&'F');
        let unit = c.get(1) == Some(&'U') && matches!(c.get(2), Some('U' | 'N'));
        let (equality, functions) = (c.get(3).copied().unwrap_or('N'), c.get(4) == Some(&'F'));
        let mut s = Settings { auto: false, ..*self };
        let pure_unit = first_order && unit && equality == 'P';
        if !self.scheme_given && !self.lpo && first_order && equality != 'N' && (functions || pure_unit) {
            s.scheme = Scheme::Rare;
        }
        if !self.precedence_given && pure_unit {
            s.base = Base::Rare;
        }
        s
    }

    /// Give `st`, a strategy's own store, the order of these settings, and
    /// its symbols their weights and precedence, from the input formulas
    /// that the strategy uses. With `definitions`, a symbol that an input
    /// equation defines weighs enough for the definition to rewrite it
    /// away, as by default. Nothing changes with the default settings.
    /// With `ord=auto`: the order chosen, as settings, and the class of the
    /// problem.
    pub fn apply(
        &self,
        st: &mut Store,
        problem: &Problem,
        using: &Using,
        definitions: bool,
    ) -> Option<String> {
        if !self.auto {
            self.set_up(st, problem, using, definitions);
            return None;
        }
        let class = Features::new(&problem.statements, problem.sorts.is_some()).class();
        let chosen = self.chosen(&class);
        chosen.set_up(st, problem, using, definitions);
        let text = chosen.settings().join(":");
        Some(format!("{} for class {class}", if text.is_empty() { "default" } else { &text }))
    }

    /// `apply` with the order of these settings as they are.
    fn set_up(&self, st: &mut Store, problem: &Problem, using: &Using, definitions: bool) {
        st.lpo = self.lpo;
        if !self.has_weights() && !self.has_precedence() {
            return;
        }
        let inputs = |goal: bool| {
            let used = move |i: usize| !using.left_out[i] && (!goal || using.goal[i]);
            problem.inputs.iter().enumerate().filter(move |x| used(x.0)).map(|x| x.1.form)
        };
        let occ = occurrences(st, inputs(false));
        if self.has_weights() {
            self.weigh(st, problem, &occ, definitions);
        }
        if self.has_precedence() {
            let goal = match moves_class(&self.moves, Class::Goal) {
                true => occurrences(st, inputs(true)),
                false => Vec::new(),
            };
            st.precedence = Some(self.precedence(st, &occ, &goal));
        }
    }

    /// The precedence of the symbols of `st`, with `occ` and `goal` their
    /// occurrences in the inputs and in the goal.
    fn precedence(&self, st: &Store, occ: &[u64], goal: &[u64]) -> Precedence {
        let key = |f: usize| {
            let (a, o, id) = (st.syms[f].arity as u64, occ[f], f as u64);
            match self.base {
                Base::Arity => (a, id, 0),
                Base::RevArity => (u64::MAX - a, id, 0),
                Base::Rare => (u64::MAX - o, a, id),
                Base::Common => (o, a, id),
                Base::Occ => (id, 0, 0),
                Base::RevOcc => (u64::MAX - id, 0, 0),
            }
        };
        let mut by: Vec<usize> = (0..st.syms.len()).collect();
        by.sort_unstable_by_key(|&f| key(f));
        let mut keys = vec![0u64; by.len()];
        for (rank, &f) in by.iter().enumerate() {
            let in_goal = goal.get(f).is_some_and(|&n| n > 0);
            keys[f] = classes(st, &self.moves, f as SymId, in_goal) << 32 | rank as u64;
        }
        Precedence { keys, moves: self.moves }
    }

    /// Give the symbols the weights of these settings; those made later
    /// weigh 1.
    fn weigh(&self, st: &mut Store, problem: &Problem, occ: &[u64], definitions: bool) {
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
            let base = |name: &str, n: u32| st.find_sym(name, n, false).map_or(1, |f| w[f as usize]);
            let defined = tptp::definition_weights(&problem.statements, &base);
            for (&(ref name, n), &x) in &defined {
                if let Some(f) = st.find_sym(name, n, false) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        /// The size as trees above which `covers` counts on the dag.
        pub(super) static DAG_ABOVE: Cell<u32> = const { Cell::new(LARGE) };
    }

    #[test]
    fn lpo_orients_by_precedence_first() {
        let mut st = Store::new();
        let (p, t) = (st.sym("p", 2, false), st.sym("t", 2, false));
        let (f, g) = (st.sym("f", 1, false), st.sym("g", 1, false));
        let (x, y, z) = (st.var(0), st.var(1), st.var(2));
        // t(x, p(y, z)) and p(t(x, y), t(x, z)), with t above p
        let pyz = st.app(p, vec![y, z]);
        let left = st.app(t, vec![x, pyz]);
        let (txy, txz) = (st.app(t, vec![x, y]), st.app(t, vec![x, z]));
        let right = st.app(p, vec![txy, txz]);
        // f(f(x)) and g(x), with g above f
        let fx = st.app(f, vec![x]);
        let ffx = st.app(f, vec![fx]);
        let gx = st.app(g, vec![x]);
        // KBO: the heavier side is above
        assert!(term_gt(&st, right, left) && !term_gt(&st, left, right));
        assert!(term_gt(&st, ffx, gx) && !term_gt(&st, gx, ffx));
        st.lpo = true;
        assert!(term_gt(&st, left, right) && !term_gt(&st, right, left));
        assert!(term_gt(&st, gx, ffx) && !term_gt(&st, ffx, gx));
        // a subterm is below, a variable only below terms that have it
        assert!(term_gt(&st, ffx, fx) && term_gt(&st, fx, x) && !term_gt(&st, fx, y));
        assert!(!term_gt(&st, x, fx) && !term_gt(&st, txy, txz) && !term_gt(&st, txz, txy));
    }

    #[test]
    fn saturated_weights_are_not_compared() {
        let mut st = Store::new();
        let (a, g) = (st.sym("a", 0, false), st.sym("g", 2, false));
        let (f, h) = (st.sym("f", 1, false), st.sym("h", 2, false));
        let (p, q, eq) = (st.sym("p", 1, true), st.sym("q", 1, true), st.sym("=", 2, true));
        // d = g(d', d') 31 times from a: its tree has 2^32 - 1 symbols
        let a = st.app(a, vec![]);
        let d = (0..31).fold(a, |d, _| st.app(g, vec![d, d]));
        let s = st.app(h, vec![d, d]);
        let fs = st.app(f, vec![s]);
        let ffs = st.app(f, vec![fs]);
        assert_eq!((size(&st, s), size(&st, fs)), (SATURATED, SATURATED));
        // h is above f, but s is not above f(s)
        assert!(!term_gt(&st, s, fs) && !term_gt(&st, fs, s));
        // a saturated weight is above one that is not
        assert!(term_gt(&st, s, a) && !term_gt(&st, a, s));
        // q is above p, but q(s) is not above p(f(s))
        let (qs, pfs, pa) = (st.atom(q, vec![s]), st.atom(p, vec![fs]), st.atom(p, vec![a]));
        assert!(!atom_gt(&st, qs, pfs) && !atom_gt(&st, pfs, qs));
        assert!(atom_gt(&st, qs, pa) && !atom_gt(&st, pa, qs));
        // nor above the equation f(f(s)) = a
        let e = st.atom(eq, vec![ffs, a]);
        let gt = |x: Lit, y: Lit| lit_gt(&st, Some(eq), x, y);
        assert!(!gt((qs, true), (e, true)) && !gt((e, true), (qs, true)));
        assert!(gt((qs, true), (pa, true)) && !gt((pa, true), (qs, true)));
    }

    #[test]
    fn literals_compare_by_mode() {
        let mut st = Store::new();
        let (p, q, eq) = (st.sym("p", 1, true), st.sym("q", 1, true), st.sym("=", 2, true));
        let (a, f) = (st.sym("a", 0, false), st.sym("f", 1, false));
        let a = st.app(a, vec![]);
        let fa = st.app(f, vec![a]);
        let ffa = st.app(f, vec![fa]);
        let (pa, pfa, qa) = (st.atom(p, vec![a]), st.atom(p, vec![ffa]), st.atom(q, vec![a]));
        let e = st.atom(eq, vec![fa, a]);
        let gt = |st: &Store, x: Lit, y: Lit| lit_gt(st, Some(eq), x, y) && !lit_gt(st, Some(eq), y, x);
        // by default by atoms: the heavier first, equations among them
        assert!(gt(&st, (pfa, true), (qa, true)) && gt(&st, (pa, false), (pa, true)));
        assert!(gt(&st, (pfa, true), (e, true)));
        st.literals = Literals::Predicate;
        // q above p, every predicate above equality
        assert!(gt(&st, (qa, true), (pfa, true)) && gt(&st, (qa, true), (pfa, false)));
        assert!(gt(&st, (pa, true), (e, true)) && gt(&st, (pfa, false), (pa, false)));
        assert!(gt(&st, (pa, false), (pa, true)));
        st.literals = Literals::Reverse;
        assert!(gt(&st, (qa, true), (pfa, true)) && gt(&st, (pa, true), (e, false)));
        // of one predicate, positive above negative, negative reversed
        assert!(gt(&st, (pa, true), (pfa, false)) && gt(&st, (pa, true), (pa, false)));
        assert!(gt(&st, (pa, false), (pfa, false)) && gt(&st, (pfa, true), (pa, true)));
    }

    #[test]
    fn the_order_is_chosen_by_class() {
        let chosen = |settings: &[&str], class: &str| {
            let mut s = Settings::default();
            settings.iter().for_each(|x| assert!(s.set(x), "{x}"));
            s.chosen(class).settings().join(":")
        };
        let auto = ["ord=auto"];
        assert_eq!(chosen(&auto, "FUUPFGS"), "kw=rare:prec=rare");
        assert_eq!(chosen(&auto, "FUNPEGS"), "kw=rare:prec=rare");
        assert_eq!(chosen(&auto, "FHUSFGM"), "kw=rare");
        assert_eq!(chosen(&auto, "FUGPFNS"), "kw=rare");
        assert_eq!(chosen(&auto, "FGUSEGS"), "");
        assert_eq!(chosen(&auto, "FGUNFGS"), "");
        assert_eq!(chosen(&auto, "HUUPFGS"), "");
        // what the strategy sets stays
        assert_eq!(chosen(&["ord=auto", "kw=common"], "FUUPFGS"), "kw=common:prec=rare");
        assert_eq!(chosen(&["ord=auto", "prec=occ"], "FUUPFGS"), "kw=rare:prec=occ");
        assert_eq!(chosen(&["ord=auto", "lpo"], "FUUPFGS"), "lpo:prec=rare");
        // even the default precedence, and kwcN only sets the constants
        assert_eq!(chosen(&["prec=arity", "ord=auto"], "FUUPFGS"), "kw=rare");
        assert_eq!(chosen(&["ord=auto", "kwc2"], "FUUPFGS"), "kw=rare:kwc2:prec=rare");
        assert_eq!(chosen(&["ord=auto", "kwe3"], "FHUSFGM"), "kw=rare:kwe3");
    }

    /// The occurrences of the variables of `ts` as `count_vars` counts them
    /// on the trees, by variable.
    fn tree_counts(st: &Store, ts: &[TermId]) -> Vec<(u32, u64)> {
        let mut cnt = Vec::new();
        ts.iter().for_each(|&t| count_vars(st, t, 1, &mut cnt));
        let mut out: Vec<(u32, u64)> = cnt.iter().map(|&(v, n)| (v, n as u64)).collect();
        out.sort_unstable();
        out
    }

    /// On random shared terms, the variables counted on the dag are those
    /// counted on the trees, and the orders on terms, atoms and literals
    /// answer the same when `covers` counts on the dag.
    #[test]
    fn dag_counts_agree_with_trees() {
        let mut st = Store::new();
        let terms = crate::under::tests::shared_terms(&mut st, 0x2545f4914f6cdd1d, 300, 4000);
        let (p, q, eq) = (st.sym("p", 2, true), st.sym("q", 1, true), st.sym("=", 2, true));
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut next = |m: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % m as u64) as usize
        };
        let (mut covered, mut above) = (0, 0);
        for _ in 0..2000 {
            let xs: Vec<TermId> = (0..1 + next(3)).map(|_| terms[next(terms.len())]).collect();
            let ys: Vec<TermId> = (0..1 + next(3)).map(|_| terms[next(terms.len())]).collect();
            let mut dag = var_counts(&st, &xs);
            dag.sort_unstable();
            assert_eq!(dag, tree_counts(&st, &xs));
            let tree = covers(&st, &xs, &ys);
            assert_eq!(covers_dag(&st, &xs, &ys), tree);
            covered += tree as usize;
            let (s, t) = (xs[0], ys[0]);
            let (a, b) = (st.atom(p, vec![s, t]), st.atom(p, vec![t, s]));
            let (c, e) = (st.atom(q, vec![xs[xs.len() - 1]]), st.atom(eq, vec![s, ys[ys.len() - 1]]));
            let answers = |st: &Store| {
                let lits = [(a, true), (b, false), (c, true), (e, false), (e, true)];
                let mut out =
                    vec![term_gt(st, s, t), term_gt(st, t, s), atom_gt(st, a, c), atom_gt(st, c, a)];
                for x in lits {
                    out.extend(lits.iter().map(|&y| lit_gt(st, Some(eq), x, y)));
                }
                out
            };
            let tree = answers(&st);
            DAG_ABOVE.set(0);
            let dag = answers(&st);
            DAG_ABOVE.set(LARGE);
            assert_eq!(tree, dag, "{} and {}", st.show_term(s), st.show_term(t));
            above += tree[0] as usize + tree[1] as usize;
        }
        assert!(covered >= 300 && covered <= 1700 && above >= 300, "{covered} covered, {above} above");
    }

    /// A variable that occurs 2^32 times in a tree is counted exactly (an
    /// `i32` wrapped), and counts that saturate are never covered.
    #[test]
    fn large_counts_are_exact() {
        let mut st = Store::new();
        let (f, g) = (st.sym("f", 1, false), st.sym("g", 2, false));
        let (p, q) = (st.sym("p", 1, true), st.sym("q", 1, true));
        let x = st.var(0);
        let fx = st.app(f, vec![x]);
        // d = g(d', d') 32 times from X, and 70 times
        let d = (0..32).fold(x, |d, _| st.app(g, vec![d, d]));
        let e = (0..70).fold(x, |d, _| st.app(g, vec![d, d]));
        let fe = st.app(f, vec![e]);
        assert_eq!(
            (var_counts(&st, &[d]), var_counts(&st, &[d, x, d])),
            (vec![(0, 1 << 32)], vec![(0, 1 << 33 | 1)])
        );
        assert_eq!(var_counts(&st, &[e]), [(0, u64::MAX)]);
        assert!(term_gt(&st, d, fx) && !term_gt(&st, fx, d));
        assert!(term_gt(&st, e, fx) && !term_gt(&st, fx, e));
        // the weights saturate too, and the counts are not compared
        assert!(!term_gt(&st, fe, e) && !term_gt(&st, e, fe));
        let (pd, qfx, pe, qfe) =
            (st.atom(p, vec![d]), st.atom(q, vec![fx]), st.atom(p, vec![e]), st.atom(q, vec![fe]));
        assert!(atom_gt(&st, pd, qfx) && !atom_gt(&st, qfx, pd));
        assert!(!atom_gt(&st, pe, qfe) && !atom_gt(&st, qfe, pe));
        assert!(lit_gt(&st, None, (pe, true), (qfx, false)) && !lit_gt(&st, None, (qfx, false), (pe, true)));
    }
}
