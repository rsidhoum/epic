//! The propositional skeleton of a formula, and the literals that justify
//! its value.

use crate::store::{AtomId, FId, FNode, Store};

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
        self.justify_by(vals, &|just| just.iter().filter(|(i, _)| open[*i as usize]).count() as u64)
    }

    /// The same, where there is a choice, the justification of least
    /// `cost` (the first one on a tie).
    pub fn justify_by(&self, vals: &[bool], cost: &Cost) -> Vec<(u32, bool)> {
        let mut out = Vec::new();
        self.justify_into(vals, cost, &mut out);
        out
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
pub type Cost<'a> = dyn Fn(&[(u32, bool)]) -> u64 + 'a;

/// The justification of one of the shapes of least cost.
fn cheapest<'a>(shapes: impl Iterator<Item = &'a Shape>, vals: &[bool], cost: &Cost) -> Vec<(u32, bool)> {
    let mut best: Option<(u64, Vec<(u32, bool)>)> = None;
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
