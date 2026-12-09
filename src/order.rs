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

use crate::clausify::Lit;
use crate::store::{AtomId, Store, SymId, TermId, TermNode};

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

fn sizes(st: &Store, args: &[TermId]) -> u32 {
    args.iter().fold(1u32, |w, &t| w.saturating_add(size(st, t)))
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
    let (wx, wy) = (sizes(st, &x.args), sizes(st, &y.args));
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
            covers(st, args, &[t]) && sizes(st, args) >= size(st, t)
        }
        (Member::Term(t), Member::Atom(a)) => {
            let args = &st.atoms[a as usize].args;
            covers(st, &[t], args) && size(st, t) > sizes(st, args)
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
