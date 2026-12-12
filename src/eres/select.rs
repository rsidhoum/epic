//! The literals of a clause that take part in inferences: the selected
//! literals, or else the maximal ones.
//!
//! The selection functions (`eres:sN`) are numbered as Vampire's, so that
//! its users recognise them. Each selects one negative literal, or every
//! maximal literal (or more): ordered resolution with selection stays
//! complete. Nothing selected stands for the maximal literals.
//! - 22, the default: the heaviest negative literal (as SPASS selects).
//! - 21: the same, but only in a clause with several maximal literals.
//! - 20 (`nosel`): nothing, the maximal literals.
//! - 1: a negative literal that no other negative literal is above (the
//!   first such), as Vampire's "maximal" selection.
//! - 0: every literal, which leaves resolution unrestricted.

use super::{Eres, lit_weight};
use crate::clausify::Lit;
use crate::order::{lit_gt, maximal};
use crate::store::Store;

/// The numbers of the selection functions of `eres:sN`.
pub(super) const SELECTIONS: &[u32] = &[0, 1, 20, 21, 22];

impl Eres {
    /// The literals selected in a new clause by the selection function
    /// (`Options::selection`); empty for none, and when `head` applies.
    pub(super) fn select(&self, st: &Store, lits: &[Lit]) -> Box<[u32]> {
        // with `head`, a positive literal greater and heavier than every
        // other one is the only maximal one: the clause resolves on it alone
        let eq = self.eq_pred();
        let head = self.opts.head
            && lits.iter().enumerate().any(|(i, &x)| {
                x.1 && lits.iter().enumerate().all(|(j, &y)| {
                    j == i || lit_gt(st, eq, x, y) && lit_weight(st, x.0) > lit_weight(st, y.0)
                })
            });
        if head {
            return Box::new([]);
        }
        let negative: Vec<usize> = (0..lits.len()).filter(|&i| !lits[i].1).collect();
        let heaviest = || {
            negative
                .iter()
                .copied()
                .max_by_key(|&i| (!self.flexible(st, lits[i].0), lit_weight(st, lits[i].0)))
        };
        let one = match self.opts.selection {
            0 => return (0..lits.len() as u32).collect(),
            1 => negative
                .iter()
                .copied()
                .find(|&i| negative.iter().all(|&j| !lit_gt(st, eq, lits[j], lits[i]))),
            20 => None,
            21 if (0..lits.len()).filter(|&i| maximal(st, eq, lits, i)).nth(1).is_none() => None,
            _ => heaviest(),
        };
        one.map(|i| i as u32).into_iter().collect()
    }

    /// The literals clause `g` infers on: the selected ones, else the
    /// maximal ones.
    pub(super) fn eligible(&self, st: &Store, g: u32) -> Vec<usize> {
        let c = &self.clauses[g as usize];
        if !c.sel.is_empty() {
            c.sel.iter().map(|&i| i as usize).collect()
        } else {
            let eq = self.eq_pred();
            (0..c.lits.len()).filter(|&i| maximal(st, eq, &c.lits, i)).collect()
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
