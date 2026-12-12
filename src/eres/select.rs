//! The literals of a clause that take part in inferences: the selected
//! literals, or else the maximal ones.

use super::{Eres, lit_weight};
use crate::clausify::Lit;
use crate::store::Store;

impl Eres {
    /// The literals selected in a new clause: its heaviest negative
    /// literal. Empty if it has no negative literal, without selection
    /// (`nosel`), and when `head` applies.
    pub(super) fn select(&self, st: &Store, lits: &[Lit]) -> Box<[u32]> {
        // with `head`, a positive literal greater and heavier than every
        // other one is the only maximal one: the clause resolves on it alone
        let eq = self.eq_pred();
        let head = self.opts.head
            && lits.iter().enumerate().any(|(i, &x)| {
                x.1 && lits.iter().enumerate().all(|(j, &y)| {
                    j == i || crate::order::lit_gt(st, eq, x, y) && lit_weight(st, x.0) > lit_weight(st, y.0)
                })
            });
        if !self.opts.select || head {
            Box::new([])
        } else {
            lits.iter()
                .enumerate()
                .filter(|(_, l)| !l.1)
                .max_by_key(|(_, l)| (!self.flexible(st, l.0), lit_weight(st, l.0)))
                .map(|(i, _)| i as u32)
                .into_iter()
                .collect()
        }
    }

    /// The literals clause `g` infers on: the selected ones, else the
    /// maximal ones.
    pub(super) fn eligible(&self, st: &Store, g: u32) -> Vec<usize> {
        let c = &self.clauses[g as usize];
        if !c.sel.is_empty() {
            c.sel.iter().map(|&i| i as usize).collect()
        } else {
            let eq = self.eq_pred();
            (0..c.lits.len()).filter(|&i| crate::order::maximal(st, eq, &c.lits, i)).collect()
        }
    }

    /// Is a single negative literal selected in clause `c`? Then, as in
    /// ordered resolution with selection, it infers on that literal alone
    /// and factors nothing.
    pub(super) fn single_negative(&self, c: u32) -> bool {
        let x = &self.clauses[c as usize];
        matches!(*x.sel, [i] if !x.lits[i as usize].1)
    }
}
