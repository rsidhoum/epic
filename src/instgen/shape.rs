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
        let mut out = Vec::new();
        self.justify_into(vals, open, &mut out);
        out
    }

    fn justify_into(&self, vals: &[bool], open: &[bool], out: &mut Vec<(u32, bool)>) {
        match self {
            Shape::Const(_) => {}
            Shape::Atom(i) => out.push((*i, vals[*i as usize])),
            Shape::Not(a) => a.justify_into(vals, open, out),
            Shape::And(xs) | Shape::Or(xs) => {
                let value = self.eval(vals);
                if value == matches!(self, Shape::And(_)) {
                    xs.iter().for_each(|x| x.justify_into(vals, open, out));
                } else {
                    out.extend(cheapest(xs.iter().filter(|x| x.eval(vals) == value), vals, open));
                }
            }
            Shape::Imp(a, b) => {
                let (na, vb) = (!a.eval(vals), b.eval(vals));
                if na || vb {
                    let sides = na.then_some(&**a).into_iter().chain(vb.then_some(&**b));
                    out.extend(cheapest(sides, vals, open));
                } else {
                    a.justify_into(vals, open, out);
                    b.justify_into(vals, open, out);
                }
            }
            Shape::Iff(a, b) => {
                a.justify_into(vals, open, out);
                b.justify_into(vals, open, out);
            }
        }
    }
}

/// The justification of one of the shapes with the fewest open occurrences.
fn cheapest<'a>(shapes: impl Iterator<Item = &'a Shape>, vals: &[bool], open: &[bool]) -> Vec<(u32, bool)> {
    let mut best: Option<(usize, Vec<(u32, bool)>)> = None;
    for s in shapes {
        let just = s.justify(vals, open);
        let cost = just.iter().filter(|(i, _)| open[*i as usize]).count();
        if best.as_ref().is_none_or(|(c, _)| cost < *c) {
            best = Some((cost, just));
            if cost == 0 {
                break;
            }
        }
    }
    best.map_or_else(Vec::new, |(_, just)| just)
}
