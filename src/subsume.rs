//! Matching and subsumption, with cheap tests that one clause cannot subsume
//! another.

use crate::clausify::Lit;
use crate::store::{AtomId, Store, TermId, TermNode};

/// Extend `bind` so that `p` becomes `t`; `trail` gets the variables bound
/// (on failure too).
pub fn match_term(
    st: &Store,
    p: TermId,
    t: TermId,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
) -> bool {
    if st.is_ground(p) {
        return p == t;
    }
    match &st.terms[p as usize].node {
        TermNode::Var(v) => match bind[*v as usize] {
            Some(x) => x == t,
            None => {
                bind[*v as usize] = Some(t);
                trail.push(*v);
                true
            }
        },
        TermNode::App(f, args) => match &st.terms[t as usize].node {
            TermNode::App(g, targs) if f == g => {
                args.iter().zip(targs.iter()).all(|(&a, &b)| match_term(st, a, b, bind, trail))
            }
            _ => false,
        },
    }
}

/// As `match_term`, for atoms.
pub fn match_atom(
    st: &Store,
    p: AtomId,
    t: AtomId,
    bind: &mut [Option<TermId>],
    trail: &mut Vec<u32>,
) -> bool {
    let (pa, ta) = (&st.atoms[p as usize], &st.atoms[t as usize]);
    pa.pred == ta.pred && pa.args.iter().zip(ta.args.iter()).all(|(&a, &b)| match_term(st, a, b, bind, trail))
}

pub fn clause_mask(st: &Store, lits: &[Lit]) -> u64 {
    let mut m = 0u64;
    for &(a, s) in lits {
        let info = &st.atoms[a as usize];
        m |= 1u64 << ((info.pred * 2 + s as u32) % 32);
        for &t in info.args.iter() {
            term_mask(st, t, &mut m);
        }
    }
    m
}

fn term_mask(st: &Store, t: TermId, m: &mut u64) {
    if let TermNode::App(f, args) = &st.terms[t as usize].node {
        *m |= 1u64 << (32 + f % 32);
        for &a in args.iter() {
            term_mask(st, a, m);
        }
    }
}

/// Literal counts by predicate and sign (buckets 0-15) and symbol counts
/// (buckets 16-31), saturating.
pub fn features(st: &Store, lits: &[Lit]) -> [u8; 32] {
    fn term(st: &Store, t: TermId, f: &mut [u8; 32]) {
        if let TermNode::App(g, args) = &st.terms[t as usize].node {
            let b = 16 + (*g % 16) as usize;
            f[b] = f[b].saturating_add(1);
            for &a in args.iter() {
                term(st, a, f);
            }
        }
    }
    let mut f = [0u8; 32];
    for &(a, s) in lits {
        let info = &st.atoms[a as usize];
        let b = ((info.pred * 2 + s as u32) % 16) as usize;
        f[b] = f[b].saturating_add(1);
        for &t in info.args.iter() {
            term(st, t, &mut f);
        }
    }
    f
}

/// Undo the bindings made since `mark`.
pub fn undo(bind: &mut [Option<TermId>], trail: &mut Vec<u32>, mark: usize) {
    while trail.len() > mark {
        let v = trail.pop().unwrap();
        bind[v as usize] = None;
    }
}
