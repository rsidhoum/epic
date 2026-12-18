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
use crate::order::{lit_gt, maximal, var_counts};
use crate::store::{Store, TermId, TermNode};
use crate::under::{LARGE, unify_atoms, vars_of};
use std::cmp::Ordering;

/// The numbers of the selection functions of `eres:sN`.
pub(super) const SELECTIONS: &[u32] = &[0, 1, 2, 3, 4, 10, 11, 20, 21, 22, 1002, 1003, 1004, 1010, 1011];

/// How many variable occurrences `t` has.
fn var_occurrences(st: &Store, t: TermId) -> u32 {
    let info = &st.terms[t as usize];
    if info.ground {
        return 0;
    }
    if info.size > LARGE {
        return var_occurrences_dag(st, t);
    }
    match &info.node {
        TermNode::Var(_) => 1,
        TermNode::App(_, args) => args.iter().map(|&a| var_occurrences(st, a)).sum(),
    }
}

/// `var_occurrences` of a term large as a tree, which may be a small dag:
/// counted on the dag (`var_counts`), at most `u32::MAX`.
#[cold]
#[inline(never)]
fn var_occurrences_dag(st: &Store, t: TermId) -> u32 {
    let n = var_counts(st, &[t]).iter().fold(0u64, |n, x| n.saturating_add(x.1));
    n.min(u32::MAX as u64) as u32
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
    let large =
        |args: &[TermId]| args.iter().fold(0u32, |n, &t| n.saturating_add(st.terms[t as usize].size)) > LARGE;
    (a.pred, x.1).cmp(&(b.pred, y.1)).then_with(|| match large(&a.args) || large(&b.args) {
        true => lex_dag(st, &a.args, &b.args),
        false => symbols(x).cmp(&symbols(y)),
    })
}

/// `lex` of the arguments of two atoms of one predicate, one of them large
/// as a tree, without writing them out. The symbols of a term in prefix
/// order are never the beginning of those of another term, so the first
/// pair of different arguments decides, and in it the first pair of
/// different symbols: both are found going down that pair, and if its
/// symbols are the same, into its first pair of different arguments.
#[cold]
#[inline(never)]
fn lex_dag<'a>(st: &'a Store, mut xs: &'a [TermId], mut ys: &'a [TermId]) -> Ordering {
    let symbol = |t: TermId| match &st.terms[t as usize].node {
        TermNode::Var(v) => (false, *v),
        TermNode::App(f, _) => (true, *f),
    };
    // terms are shared: different ids are different terms
    while let Some((&s, &t)) = xs.iter().zip(ys).find(|(s, t)| s != t) {
        match symbol(s).cmp(&symbol(t)) {
            Ordering::Equal => (xs, ys) = (st.args(s), st.args(t)),
            order => return order,
        }
    }
    Ordering::Equal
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
                let occurrences =
                    atom.args.iter().fold(0u32, |n, &t| n.saturating_add(var_occurrences(st, t)));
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::AtomId;
    use crate::unify::tests::next;

    /// On random literals of shared terms, `lex_dag` orders the arguments
    /// as their symbols written out in prefix order, and the variable
    /// occurrences counted on the dag are those of the trees.
    #[test]
    fn dag_keys_agree_with_trees() {
        let mut st = Store::new();
        let terms = crate::under::tests::shared_terms(&mut st, 0x2545f4914f6cdd1d, 300, 4000);
        let p = st.sym("p", 2, true);
        let symbols = |st: &Store, a: AtomId| {
            let mut out = Vec::new();
            st.atoms[a as usize].args.iter().for_each(|&t| prefix(st, t, &mut out));
            out
        };
        let mut seed = 0x9e3779b97f4a7c15;
        let mut orders = [0; 3];
        for _ in 0..2000 {
            let s: Vec<TermId> = (0..2).map(|_| terms[next(&mut seed, terms.len())]).collect();
            let mut t: Vec<TermId> = (0..2).map(|_| terms[next(&mut seed, terms.len())]).collect();
            // often the same first argument, sometimes the same literal
            for i in 0..2 {
                if next(&mut seed, 2 + 2 * i) == 0 {
                    t[i] = s[i];
                }
            }
            let (a, b) = (st.atom(p, s), st.atom(p, t));
            let order = symbols(&st, a).cmp(&symbols(&st, b));
            assert_eq!(lex_dag(&st, &st.atoms[a as usize].args, &st.atoms[b as usize].args), order);
            assert_eq!(lex(&st, (a, true), (b, true)), order);
            orders[(order as i8 + 1) as usize] += 1;
        }
        assert!(orders.iter().all(|&n| n >= 100), "{orders:?}");
        for &t in &terms {
            assert_eq!(var_occurrences(&st, t), var_occurrences_dag(&st, t));
        }
    }

    /// Two literals of more than 2^40 symbols as trees, which differ deep
    /// inside, compare at once, and their variable occurrences are counted
    /// at once.
    #[test]
    fn huge_literals_compare_at_once() {
        let mut st = Store::new();
        let (p, g, h) = (st.sym("p", 1, true), st.sym("g", 2, false), st.sym("h", 2, false));
        let (a, b) = (st.sym("a", 0, false), st.sym("b", 0, false));
        let (a, b, x) = (st.app(a, vec![]), st.app(b, vec![]), st.var(0));
        let (hxa, hxb) = (st.app(h, vec![x, a]), st.app(h, vec![x, b]));
        // d = g(d', d') 40 times from h(X, a), and from h(X, b)
        let mut nest = |t: TermId, n: usize| (0..n).fold(t, |d, _| st.app(g, vec![d, d]));
        let (da, db, d30) = (nest(hxa, 40), nest(hxb, 40), nest(x, 30));
        let (pa, pb) = (st.atom(p, vec![da]), st.atom(p, vec![db]));
        // the first symbols that differ are a and b, a made first
        assert_eq!(lex(&st, (pa, true), (pb, true)), Ordering::Less);
        assert_eq!(lex(&st, (pb, false), (pa, false)), Ordering::Greater);
        assert_eq!(lex(&st, (pa, false), (pb, true)), Ordering::Less);
        assert_eq!(lex(&st, (pb, true), (pb, true)), Ordering::Equal);
        assert_eq!((var_occurrences(&st, da), var_occurrences(&st, d30)), (u32::MAX, 1 << 30));
    }
}
