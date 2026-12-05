//! A Knuth-Bendix order on atoms and literals, for ordered resolution.
//!
//! Every symbol and variable weighs 1; the precedence orders symbols by
//! arity, then by id. Epsilon terms are applications of their type symbols,
//! like any other function. Literals compare by their atoms, and a negative
//! literal is above the positive literal of the same atom.

use crate::store::{AtomId, Store, TermId, TermNode};
use rustc_hash::FxHashMap;

/// The weight of `t`: its symbols and variables, counted with repetition
/// (saturating).
fn weight(st: &Store, t: TermId) -> u32 {
    match &st.terms[t as usize].node {
        TermNode::Var(_) => 1,
        TermNode::App(_, args) => {
            let mut w = 1u32;
            for &a in args.iter() {
                w = w.saturating_add(weight(st, a));
            }
            w
        }
    }
}

/// Add `d` to the count of every variable occurrence of `t`.
fn count_vars(st: &Store, t: TermId, d: i32, cnt: &mut FxHashMap<u32, i32>) {
    if st.terms[t as usize].ground {
        return;
    }
    match &st.terms[t as usize].node {
        TermNode::Var(v) => *cnt.entry(*v).or_insert(0) += d,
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

/// `s > t` in the order on terms.
pub fn term_gt(st: &Store, s: TermId, t: TermId) -> bool {
    if s == t {
        return false;
    }
    let mut cnt = FxHashMap::default();
    count_vars(st, s, 1, &mut cnt);
    count_vars(st, t, -1, &mut cnt);
    if cnt.values().any(|&c| c < 0) {
        return false;
    }
    let (ws, wt) = (weight(st, s), weight(st, t));
    if ws != wt {
        return ws > wt;
    }
    match (&st.terms[s as usize].node, &st.terms[t as usize].node) {
        (TermNode::App(f, xs), TermNode::App(g, ys)) => {
            if f != g {
                return prec_gt(st, *f, *g);
            }
            for (&x, &y) in xs.iter().zip(ys.iter()) {
                if x != y {
                    return term_gt(st, x, y);
                }
            }
            false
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
    let mut cnt = FxHashMap::default();
    for &t in x.args.iter() {
        count_vars(st, t, 1, &mut cnt);
    }
    for &t in y.args.iter() {
        count_vars(st, t, -1, &mut cnt);
    }
    if cnt.values().any(|&c| c < 0) {
        return false;
    }
    let wx = x.args.iter().fold(1u32, |w, &t| w.saturating_add(weight(st, t)));
    let wy = y.args.iter().fold(1u32, |w, &t| w.saturating_add(weight(st, t)));
    if wx != wy {
        return wx > wy;
    }
    if x.pred != y.pred {
        return prec_gt(st, x.pred, y.pred);
    }
    for (&s, &t) in x.args.iter().zip(y.args.iter()) {
        if s != t {
            return term_gt(st, s, t);
        }
    }
    false
}

/// `(a, s) > (b, t)` on literals (`true` positive): by atom, and the
/// negative literal above the positive one of the same atom.
pub fn lit_gt(st: &Store, (a, s): (AtomId, bool), (b, t): (AtomId, bool)) -> bool {
    if a == b {
        return !s && t;
    }
    atom_gt(st, a, b)
}

/// Is literal `i` of `lits` maximal (no literal above it)?
pub fn maximal(st: &Store, lits: &[(AtomId, bool)], i: usize) -> bool {
    lits.iter().enumerate().all(|(j, &l)| j == i || !lit_gt(st, l, lits[i]))
}
