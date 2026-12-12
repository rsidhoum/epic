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
//! - 2, 3, 4, 10: the best negative literal, unless the maximal literals
//!   are all better than it: then those, as Vampire's complete selections
//!   by its literal comparators. Better is, criterion after criterion
//!   (`quality`), then by `lex`: for 2, heavier; for 3, not a positive
//!   equation, fewer variables as arguments, fewer distinct variables; for
//!   4, not a positive equation, fewer variables as arguments, fewer
//!   variable occurrences, heavier; for 10, a negative equation, heavier,
//!   negative.
//! - 1002, 1003, 1004, 1010: the best literal alone, as 2, 3, 4 and 10
//!   rank them, positive or not, maximal or not. Not complete: a proof
//!   may need an inference on a literal that is never selected.
//! - 11 (lookahead): the negative literal that resolves with the fewest
//!   literals of the active clauses, the best by the criteria of 3 among
//!   those; the only maximal literal is a candidate too if it is
//!   positive. The fewer inferences now, the fewer clauses to wait. The
//!   count needs the active clauses as they are when the clause is given,
//!   so these are decided then (`lookahead`), not when it is made.
//!   Superpositions are not counted.
//! - 1011: the same among all literals; not complete.
//!
//! With `smaxN` or `sposN`, a clause of more than N literals, or with
//! fewer than N positive ones, selects nothing (`unselectable`), as E can
//! limit its selection. A complete selection stays complete: selecting
//! nothing in any clause is allowed.
//!
//! A negative number (`s-N`) swaps the signs of literals for selection
//! (`negative`), except those of equations, as in Vampire: positive
//! literals are selected where N selects negative ones. Without equality
//! that is the same calculus on the problem with every predicate replaced
//! by its negation, so it stays complete if N is.

use super::{Eres, lit_weight};
use crate::clausify::Lit;
use crate::order::{lit_gt, maximal};
use crate::store::{Store, TermId, TermNode};
use crate::under::{unify_atoms, vars_of};
use std::cmp::Ordering;

/// The numbers of the selection functions of `eres:sN`.
pub(super) const SELECTIONS: &[u32] = &[0, 1, 2, 3, 4, 10, 11, 20, 21, 22, 1002, 1003, 1004, 1010, 1011];

/// How many variable occurrences `t` has.
fn var_occurrences(st: &Store, t: TermId) -> u32 {
    if st.terms[t as usize].ground {
        return 0;
    }
    match &st.terms[t as usize].node {
        TermNode::Var(_) => 1,
        TermNode::App(_, args) => args.iter().map(|&a| var_occurrences(st, a)).sum(),
    }
}

/// The symbols of `t` in prefix order, a variable as `(false, v)` below
/// every symbol `(true, f)`.
fn prefix(st: &Store, t: TermId, out: &mut Vec<(bool, u32)>) {
    match &st.terms[t as usize].node {
        TermNode::Var(v) => out.push((false, *v)),
        TermNode::App(f, args) => {
            out.push((true, *f));
            for &a in args.iter() {
                prefix(st, a, out);
            }
        }
    }
}

/// Vampire's last tie-break between literals: by predicate and sign
/// (positive above), then symbol by symbol in prefix order.
fn lex(st: &Store, x: Lit, y: Lit) -> Ordering {
    let symbols = |l: Lit| {
        let mut out = Vec::new();
        st.atoms[l.0 as usize].args.iter().for_each(|&t| prefix(st, t, &mut out));
        out
    };
    let (a, b) = (&st.atoms[x.0 as usize], &st.atoms[y.0 as usize]);
    (a.pred, x.1).cmp(&(b.pred, y.1)).then_with(|| symbols(x).cmp(&symbols(y)))
}

impl Eres {
    /// The literals selected in a new clause by the selection function
    /// (`Options::selection`); empty for none, and when `head` applies.
    pub(super) fn select(&self, st: &Store, lits: &[Lit]) -> Box<[u32]> {
        if self.headed(st, lits) {
            return Box::new([]);
        }
        let eq = self.eq_pred();
        let negative: Vec<usize> = (0..lits.len()).filter(|&i| self.negative(st, lits[i])).collect();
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
            2 | 3 | 4 | 10 => self.complete_best(st, lits),
            1002 | 1003 | 1004 | 1010 => self.ranked(st, lits).first().copied(),
            // decided when the clause is given
            11 | 1011 => None,
            20 => None,
            21 if (0..lits.len()).filter(|&i| maximal(st, eq, lits, i)).nth(1).is_none() => None,
            _ => heaviest(),
        };
        one.map(|i| i as u32).into_iter().collect()
    }

    /// Is a clause of literals `lits` left without selection by `smaxN`
    /// (more than N literals) or `sposN` (fewer than N positive ones, for
    /// the selection)?
    pub(super) fn unselectable(&self, st: &Store, lits: &[Lit]) -> bool {
        let (max, pos) = (self.opts.select_max as usize, self.opts.select_pos as usize);
        lits.len() > max || pos > 0 && lits.iter().filter(|&&l| !self.negative(st, l)).count() < pos
    }

    /// With `head`: is a positive literal greater and heavier than every
    /// other one? It is then the only maximal one, and the clause resolves
    /// on it alone.
    fn headed(&self, st: &Store, lits: &[Lit]) -> bool {
        let eq = self.eq_pred();
        self.opts.head
            && lits.iter().enumerate().any(|(i, &x)| {
                x.1 && lits.iter().enumerate().all(|(j, &y)| {
                    j == i || lit_gt(st, eq, x, y) && lit_weight(st, x.0) > lit_weight(st, y.0)
                })
            })
    }

    /// The literal selected in clause `g` by selection 11 or 1011, now
    /// that it is given: of the candidates, one that resolves with the
    /// fewest literals of the active clauses, and of those the best by
    /// `quality` and then `lex`, as Vampire's lookahead selection. The
    /// candidates of 11 are the negative literals, and the maximal literal
    /// if it is the only one and positive (nothing when no literal is
    /// negative); those of 1011 are all literals.
    pub(super) fn lookahead(&mut self, st: &Store, g: u32) -> Box<[u32]> {
        let lits = self.clauses[g as usize].lits.clone();
        if self.headed(st, &lits) {
            return Box::new([]);
        }
        let mut cands: Vec<usize> = (0..lits.len()).collect();
        if self.opts.selection == 11 {
            let eq = self.eq_pred();
            let maximal: Vec<usize> = cands.iter().copied().filter(|&i| maximal(st, eq, &lits, i)).collect();
            cands.retain(|&i| self.negative(st, lits[i]));
            if cands.is_empty() {
                return Box::new([]);
            }
            if let [m] = maximal[..]
                && !self.negative(st, lits[m])
            {
                cands.push(m);
            }
        }
        if cands.len() > 1 {
            self.stats.lookahead += 1;
            let mut fewest = usize::MAX;
            let mut counts = Vec::with_capacity(cands.len());
            for &i in &cands {
                let n = self.resolvents(st, g, lits[i], fewest);
                fewest = fewest.min(n);
                counts.push(n);
            }
            let quality: Vec<[u32; 4]> = lits.iter().map(|&l| self.quality(st, l)).collect();
            let best = (cands.iter().copied().zip(counts))
                .filter(|&(_, n)| n == fewest)
                .map(|(i, _)| i)
                .max_by(|&i, &j| quality[i].cmp(&quality[j]).then_with(|| lex(st, lits[i], lits[j])));
            cands = best.into_iter().collect();
        }
        cands.iter().map(|&i| i as u32).collect()
    }

    /// How many literals of the active clauses literal `l` of clause `g`
    /// resolves with: its partners in the index that unify with it.
    /// Counting stops above `limit`.
    fn resolvents(&mut self, st: &Store, g: u32, (a, s): Lit, limit: usize) -> usize {
        let na = self.clauses[g as usize].nvars as usize;
        let mut n = 0;
        for (c, j) in self.partners(st, a, !s) {
            let x = &self.clauses[c as usize];
            self.u.reset(na, x.nvars as usize);
            if unify_atoms(st, &mut self.u, a, 0, x.lits[j as usize].0, 1) {
                n += 1;
                if n > limit {
                    break;
                }
            }
        }
        n
    }

    /// What selection 2, 3, 4 or 10 (and 1002 ...) looks at in a literal,
    /// criterion after criterion: greater is better. 11 and 1011 break
    /// ties as 3.
    fn quality(&self, st: &Store, l: Lit) -> [u32; 4] {
        let atom = &st.atoms[l.0 as usize];
        let eq = Some(atom.pred) == self.eq_pred();
        let fewest = |n: usize| u32::MAX - n as u32;
        let is_var = |t: &&TermId| matches!(st.terms[**t as usize].node, TermNode::Var(_));
        let top = fewest(atom.args.iter().filter(is_var).count());
        let weight = lit_weight(st, l.0);
        match self.opts.selection % 1000 {
            2 => [weight, 0, 0, 0],
            3 | 11 => {
                let mut vars = Vec::new();
                atom.args.iter().for_each(|&t| vars_of(st, t, &mut vars));
                [!(eq && l.1) as u32, top, fewest(vars.len()), 0]
            }
            4 => {
                let occurrences: u32 = atom.args.iter().map(|&t| var_occurrences(st, t)).sum();
                [!(eq && l.1) as u32, top, fewest(occurrences as usize), weight]
            }
            _ => [(eq && !l.1) as u32, weight, self.negative(st, l) as u32, 0],
        }
    }

    /// The literals of `lits`, the best first, by `quality` and then `lex`.
    fn ranked(&self, st: &Store, lits: &[Lit]) -> Vec<usize> {
        let quality: Vec<[u32; 4]> = lits.iter().map(|&l| self.quality(st, l)).collect();
        let mut order: Vec<usize> = (0..lits.len()).collect();
        order.sort_by(|&i, &j| quality[j].cmp(&quality[i]).then_with(|| lex(st, lits[j], lits[i])));
        order
    }

    /// The best literal of `lits` if it is negative; else the best negative
    /// literal better than one of the maximal literals; else `None`, for
    /// the maximal literals.
    fn complete_best(&self, st: &Store, lits: &[Lit]) -> Option<usize> {
        let order = self.ranked(st, lits);
        // the first negative literal not after the worst maximal one
        let eq = self.eq_pred();
        let last = order.iter().rposition(|&i| maximal(st, eq, lits, i))?;
        order[..=last].iter().copied().find(|&i| self.negative(st, lits[i]))
    }

    /// Is `l` negative for the selection? With a negative selection number,
    /// positive instead, unless it is an equation.
    pub(super) fn negative(&self, st: &Store, l: Lit) -> bool {
        let eq = Some(st.atoms[l.0 as usize].pred) == self.eq_pred();
        !l.1 ^ (self.opts.reversed && !eq)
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

    /// Is a single literal selected in clause `c`, negative for the
    /// selection? Then, as in ordered resolution with selection, it infers
    /// on that literal alone and factors nothing.
    pub(super) fn single_negative(&self, st: &Store, c: u32) -> bool {
        let x = &self.clauses[c as usize];
        matches!(*x.sel, [i] if self.negative(st, x.lits[i as usize]))
    }
}
