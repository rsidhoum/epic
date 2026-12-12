//! The propositional skeleton of a formula, and the literals that justify
//! its value; and the criteria by which a justification may be chosen.

use crate::store::{AtomId, FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use rustc_hash::FxHashSet;

/// Propositional skeleton of an epsilon body, with numbered atom occurrences.
pub enum Shape {
    Const(bool),
    Atom(u32),
    Not(Box<Shape>),
    And(Vec<Shape>),
    Or(Vec<Shape>),
    Imp(Box<Shape>, Box<Shape>),
    Iff(Box<Shape>, Box<Shape>),
}

impl Shape {
    /// The shape of `f`; `occ` gets its atom occurrences, in order.
    pub fn new(st: &Store, f: FId, occ: &mut Vec<AtomId>) -> Shape {
        match &st.forms[f as usize] {
            FNode::True => Shape::Const(true),
            FNode::False => Shape::Const(false),
            FNode::Atom(a) => {
                occ.push(*a);
                Shape::Atom(occ.len() as u32 - 1)
            }
            FNode::Not(a) => Shape::Not(Box::new(Shape::new(st, *a, occ))),
            FNode::And(xs) => Shape::And(xs.iter().map(|&x| Shape::new(st, x, occ)).collect()),
            FNode::Or(xs) => Shape::Or(xs.iter().map(|&x| Shape::new(st, x, occ)).collect()),
            FNode::Imp(a, b) => {
                let a = Shape::new(st, *a, occ);
                Shape::Imp(Box::new(a), Box::new(Shape::new(st, *b, occ)))
            }
            FNode::Iff(a, b) => {
                let a = Shape::new(st, *a, occ);
                Shape::Iff(Box::new(a), Box::new(Shape::new(st, *b, occ)))
            }
        }
    }

    /// The value, given those of the atom occurrences.
    pub fn eval(&self, vals: &[bool]) -> bool {
        match self {
            Shape::Const(b) => *b,
            Shape::Atom(i) => vals[*i as usize],
            Shape::Not(a) => !a.eval(vals),
            Shape::And(xs) => xs.iter().all(|x| x.eval(vals)),
            Shape::Or(xs) => xs.iter().any(|x| x.eval(vals)),
            Shape::Imp(a, b) => !a.eval(vals) || b.eval(vals),
            Shape::Iff(a, b) => a.eval(vals) == b.eval(vals),
        }
    }

    /// Atom occurrences (with their values) that justify the value. Where
    /// there is a choice, the justification with the fewest `open` ones.
    pub fn justify(&self, vals: &[bool], open: &[bool]) -> Vec<(u32, bool)> {
        self.justify_by(vals, &|just| just.iter().filter(|(i, _)| open[*i as usize]).count() as u128)
    }

    /// The same, where there is a choice, the justification of least
    /// `cost` (the first one on a tie).
    pub fn justify_by(&self, vals: &[bool], cost: &Cost) -> Vec<(u32, bool)> {
        let mut out = Vec::new();
        self.justify_into(vals, cost, &mut out);
        out
    }

    /// The literals (atom occurrences with their signs) of a disjunction
    /// that is the shape (`pos`) or its negation, as a clause is; false if
    /// it is none (a conjunction of two formulas or more, an equivalence,
    /// a constant true).
    pub fn clause(&self, pos: bool, out: &mut Vec<(u32, bool)>) -> bool {
        match self {
            Shape::Const(b) => *b != pos,
            Shape::Atom(i) => {
                out.push((*i, pos));
                true
            }
            Shape::Not(a) => a.clause(!pos, out),
            Shape::Or(xs) | Shape::And(xs) if matches!(self, Shape::Or(_)) == pos || xs.len() == 1 => {
                xs.iter().all(|x| x.clause(pos, out))
            }
            Shape::Imp(a, b) if pos => a.clause(false, out) && b.clause(true, out),
            _ => false,
        }
    }

    fn justify_into(&self, vals: &[bool], cost: &Cost, out: &mut Vec<(u32, bool)>) {
        match self {
            Shape::Const(_) => {}
            Shape::Atom(i) => out.push((*i, vals[*i as usize])),
            Shape::Not(a) => a.justify_into(vals, cost, out),
            Shape::And(xs) | Shape::Or(xs) => {
                let value = self.eval(vals);
                if value == matches!(self, Shape::And(_)) {
                    xs.iter().for_each(|x| x.justify_into(vals, cost, out));
                } else {
                    out.extend(cheapest(xs.iter().filter(|x| x.eval(vals) == value), vals, cost));
                }
            }
            Shape::Imp(a, b) => {
                let (na, vb) = (!a.eval(vals), b.eval(vals));
                if na || vb {
                    let sides = na.then_some(&**a).into_iter().chain(vb.then_some(&**b));
                    out.extend(cheapest(sides, vals, cost));
                } else {
                    a.justify_into(vals, cost, out);
                    b.justify_into(vals, cost, out);
                }
            }
            Shape::Iff(a, b) => {
                a.justify_into(vals, cost, out);
                b.justify_into(vals, cost, out);
            }
        }
    }
}

/// The cost of a justification: its atom occurrences with their values.
pub type Cost<'a> = dyn Fn(&[(u32, bool)]) -> u128 + 'a;

/// The justification of one of the shapes of least cost.
fn cheapest<'a>(shapes: impl Iterator<Item = &'a Shape>, vals: &[bool], cost: &Cost) -> Vec<(u32, bool)> {
    let mut best: Option<(u128, Vec<(u32, bool)>)> = None;
    for s in shapes {
        let just = s.justify_by(vals, cost);
        let c = cost(&just);
        if best.as_ref().is_none_or(|(b, _)| c < *b) {
            best = Some((c, just));
            if c == 0 {
                break;
            }
        }
    }
    best.map_or_else(Vec::new, |(_, just)| just)
}

/// The names of the criteria of `Criteria`, as iProver names them.
const CRITERIA: [&str; 7] = ["sign", "ground", "prop", "num_var", "num_symb", "depth", "conj_symb"];

/// A lexicographic order on literals, as iProver's --inst_lit_sel, by
/// which a justification is chosen (`sel=`): criteria in turn, each with
/// a direction, `+` when more (or true) is better. The literal `(atom,
/// true)` is positive. `num_var` counts the occurrences of variables,
/// `num_symb` those of symbols and variables, `depth` is that of the
/// atom (1 for a constant or a variable), `conj_symb` says whether the
/// atom has a predicate or function symbol of a conjecture. A
/// justification is as good as its worst literal; on a tie, an instance
/// takes the one with the fewest open literals, then the first one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Criteria {
    /// Criterion `c` (an index into `CRITERIA`) as `c + 1` with `+`, as
    /// `-(c + 1)` with `-`; 0 past the end.
    list: [i8; 8],
}

/// The list as `Criteria::parse` reads it.
impl std::fmt::Display for Criteria {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        for &c in self.list.iter().take_while(|&&c| c != 0) {
            let sign = if c > 0 { '+' } else { '-' };
            write!(f, "{sign}{}", CRITERIA[c.unsigned_abs() as usize - 1])?;
        }
        Ok(())
    }
}

impl Criteria {
    /// Reads a list as `+sign-num_var`; `None` if it is empty, too long,
    /// or has an unknown criterion.
    pub fn parse(s: &str) -> Option<Criteria> {
        let mut list = [0i8; 8];
        let mut n = 0;
        let mut rest = s;
        while !rest.is_empty() {
            let more = match rest.as_bytes()[0] {
                b'+' => true,
                b'-' => false,
                _ => return None,
            };
            let end = rest[1..].find(['+', '-']).map_or(rest.len(), |i| i + 1);
            let c = CRITERIA.iter().position(|&x| x == &rest[1..end])? as i8 + 1;
            *list.get_mut(n)? = if more { c } else { -c };
            n += 1;
            rest = &rest[end..];
        }
        (n > 0).then_some(Criteria { list })
    }

    pub fn is_empty(&self) -> bool {
        self.list[0] == 0
    }

    /// Does an order use the symbols of the conjecture?
    pub fn uses_conjecture(&self) -> bool {
        self.list.iter().any(|&c| c.unsigned_abs() as usize == CRITERIA.len())
    }

    /// The rank of a literal: the smaller, the better. Each criterion is a
    /// byte, the first one the most significant.
    pub fn rank(&self, st: &Store, conj: &FxHashSet<SymId>, (atom, val): (AtomId, bool)) -> u64 {
        let a = &st.atoms[atom as usize];
        let mut key = 0u64;
        for &c in self.list.iter().take_while(|&&c| c != 0) {
            let x: u64 = match c.unsigned_abs() {
                1 => val as u64,
                2 => a.ground as u64,
                3 => a.args.is_empty() as u64,
                4 => a.args.iter().map(|&t| occurrences(st, t)).sum(),
                5 => 1 + a.args.iter().map(|&t| st.terms[t as usize].size as u64).sum::<u64>(),
                6 => 1 + a.args.iter().map(|&t| depth(st, t)).max().unwrap_or(0),
                _ => (conj.contains(&a.pred) || a.args.iter().any(|&t| has_symbol(st, t, conj))) as u64,
            };
            let x = x.min(255);
            key = key << 8 | if c > 0 { 255 - x } else { x };
        }
        key
    }
}

/// The occurrences of variables in `t`.
fn occurrences(st: &Store, t: TermId) -> u64 {
    match &st.terms[t as usize].node {
        TermNode::Var(_) => 1,
        _ if st.is_ground(t) => 0,
        TermNode::App(_, xs) => xs.iter().map(|&x| occurrences(st, x)).sum(),
    }
}

/// The depth of `t`: 1 for a constant or a variable.
fn depth(st: &Store, t: TermId) -> u64 {
    1 + st.args(t).iter().map(|&x| depth(st, x)).max().unwrap_or(0)
}

/// Does `t` have a function symbol of `syms` (not inside an epsilon term)?
fn has_symbol(st: &Store, t: TermId, syms: &FxHashSet<SymId>) -> bool {
    match &st.terms[t as usize].node {
        TermNode::Var(_) => false,
        TermNode::App(f, xs) => {
            let eps = matches!(st.syms[*f as usize].kind, SymKind::Eps(_));
            !eps && syms.contains(f) || xs.iter().any(|&x| has_symbol(st, x, syms))
        }
    }
}

/// The predicate and function symbols of a formula, epsilon terms left
/// out but their arguments.
pub fn symbols(st: &Store, f: FId, out: &mut FxHashSet<SymId>) {
    fn term(st: &Store, t: TermId, out: &mut FxHashSet<SymId>) {
        if let TermNode::App(f, xs) = &st.terms[t as usize].node {
            if !matches!(st.syms[*f as usize].kind, SymKind::Eps(_)) {
                out.insert(*f);
            }
            xs.iter().for_each(|&x| term(st, x, out));
        }
    }
    match &st.forms[f as usize] {
        FNode::True | FNode::False => {}
        FNode::Atom(a) => {
            let a = &st.atoms[*a as usize];
            out.insert(a.pred);
            a.args.iter().for_each(|&t| term(st, t, out));
        }
        FNode::Not(a) => symbols(st, *a, out),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| symbols(st, x, out)),
        FNode::Imp(a, b) | FNode::Iff(a, b) => {
            symbols(st, *a, out);
            symbols(st, *b, out);
        }
    }
}
