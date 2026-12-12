//! The weight `w` by which the queues of `eres` and `unit` order clauses,
//! with parameters.
//!
//! By default it is the number of symbols, where an epsilon term counts one
//! more than its largest argument, as the store weighs terms. The
//! parameters weigh function and predicate symbols, variables and epsilon
//! symbols apart, and multiply the weight of positive literals and of the
//! heaviest literal of a clause (by tenths), as E's weight functions do.
//! They change the order of the queues only: the limits on the weight of
//! what is kept stay on the number of symbols.

use crate::clausify::Lit;
use crate::store::{AtomId, Store, SymKind, TermId, TermNode};
use crate::unify::Unifier;

/// The parameters of `w`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Weights {
    /// A function or predicate symbol.
    pub fw: u32,
    /// A variable.
    pub vw: u32,
    /// An epsilon symbol; 0: as `fw`.
    pub ew: u32,
    /// A positive literal weighs `pm` tenths of its weight.
    pub pm: u32,
    /// The heaviest literal of a clause weighs `ml` tenths of its weight.
    pub ml: u32,
}

impl Default for Weights {
    fn default() -> Self {
        Weights { fw: 1, vw: 1, ew: 0, pm: 10, ml: 10 }
    }
}

impl Weights {
    /// Reads a setting `fwN`, `vwN`, `ewN`, `pmN` or `mlN` (split by
    /// `strategy::setting`); false if it is none of them.
    pub fn set(&mut self, name: &str, n: u32) -> bool {
        match name {
            "fw" => self.fw = n,
            "vw" => self.vw = n,
            "ew" => self.ew = n,
            "pm" => self.pm = n,
            "ml" => self.ml = n,
            _ => return false,
        }
        true
    }

    /// Do they give the number of symbols?
    fn neutral(&self) -> bool {
        Weights { ew: 0, ..*self } == Weights::default() && self.ew <= 1
    }
}

/// The weights of terms, remembered: terms never change.
pub struct Weigher {
    w: Weights,
    neutral: bool,
    /// The weight of each term without a unifier, `u32::MAX` if not known.
    memo: Vec<u32>,
}

impl Weigher {
    pub fn new(w: Weights) -> Self {
        Weigher { w, neutral: w.neutral(), memo: Vec::new() }
    }

    /// The weight of a clause; `sym`, its number of symbols, when the
    /// parameters are the default ones.
    pub fn clause(&mut self, st: &Store, lits: &[Lit], sym: u32) -> u32 {
        if self.neutral {
            return sym;
        }
        let lits: Vec<u64> = lits.iter().map(|&(a, s)| self.lit(st, a, s, None)).collect();
        self.total(&lits)
    }

    /// The weight of literal `a` of sign `s` at bank `b` under the unifier,
    /// as `under::canon_under` weighs it; `sym` when the parameters are the
    /// default ones.
    pub fn lit_under(&mut self, st: &Store, u: &Unifier, a: AtomId, s: bool, b: u8, sym: u32) -> u32 {
        if self.neutral {
            return sym;
        }
        let w = self.lit(st, a, s, Some((u, b)));
        self.total(&[w])
    }

    /// A clause from the weights of its literals, in hundredths: their sum,
    /// the heaviest counted `ml` tenths, rounded.
    fn total(&self, lits: &[u64]) -> u32 {
        let sum = lits.iter().fold(0u64, |s, &w| s.saturating_add(w));
        let max = lits.iter().copied().max().unwrap_or(0);
        let w = (sum - max).saturating_add(max.saturating_mul(self.w.ml as u64) / 10);
        (w.saturating_add(50) / 100).min(u32::MAX as u64) as u32
    }

    /// A literal, in hundredths.
    fn lit(&mut self, st: &Store, a: AtomId, s: bool, under: Option<(&Unifier, u8)>) -> u64 {
        let args = st.atoms[a as usize].args.iter();
        let w = args.fold(self.w.fw as u64, |w, &t| w.saturating_add(self.term(st, t, under)));
        w.saturating_mul(10 * if s { self.w.pm } else { 10 } as u64)
    }

    /// A term, under the unifier if there is one.
    fn term(&mut self, st: &Store, t: TermId, under: Option<(&Unifier, u8)>) -> u64 {
        let (t, under) = match under {
            Some((u, b)) => {
                let (t, b) = u.deref(st, t, b);
                // a term with variables weighs what they are bound to
                (t, (!st.terms[t as usize].ground).then_some((u, b)))
            }
            None => (t, None),
        };
        let known = under.is_none();
        if known && let Some(&w) = self.memo.get(t as usize).filter(|&&w| w != u32::MAX) {
            return w as u64;
        }
        let w = match &st.terms[t as usize].node {
            TermNode::Var(_) => self.w.vw as u64,
            TermNode::App(f, args) => {
                if let SymKind::Eps(_) = st.syms[*f as usize].kind {
                    let ew = if self.w.ew == 0 { self.w.fw } else { self.w.ew };
                    let max = args.iter().map(|&x| self.term(st, x, under)).max().unwrap_or(0);
                    max.saturating_add(ew as u64)
                } else {
                    args.iter().fold(self.w.fw as u64, |w, &x| w.saturating_add(self.term(st, x, under)))
                }
            }
        };
        if known {
            if self.memo.len() <= t as usize {
                self.memo.resize(st.terms.len().max(t as usize + 1), u32::MAX);
            }
            self.memo[t as usize] = w.min(u32::MAX as u64 - 1) as u32;
        }
        w
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `p(f(X, a), eps x. q(x, X))` and `~ q(a, Y)`.
    fn clause(st: &mut Store) -> Vec<Lit> {
        let (p, q) = (st.sym("p", 2, true), st.sym("q", 2, true));
        let (f, a) = (st.sym("f", 2, false), st.sym("a", 0, false));
        let (x, y, z) = (st.var(0), st.var(1), st.var(100));
        let a = st.app(a, vec![]);
        let fxa = st.app(f, vec![x, a]);
        let qzx = st.atom(q, vec![z, x]);
        let body = st.f_atom(qzx);
        let e = st.epsilon(100, body, true);
        vec![(st.atom(p, vec![fxa, e]), true), (st.atom(q, vec![a, y]), false)]
    }

    fn sym(st: &Store, lits: &[Lit]) -> u32 {
        let lit =
            |a: AtomId| st.atoms[a as usize].args.iter().map(|&t| st.terms[t as usize].weight).sum::<u32>();
        lits.iter().map(|&(a, _)| 1 + lit(a)).sum()
    }

    #[test]
    fn the_default_weight_is_the_number_of_symbols() {
        let mut st = Store::new();
        let lits = clause(&mut st);
        // p, f, X, a, and the epsilon term over X; q, a, Y
        assert_eq!(sym(&st, &lits), 9);
        let mut w = Weigher::new(Weights::default());
        assert!(w.neutral);
        assert_eq!(w.clause(&st, &lits, 9), 9);
        // the same without the shortcut
        w.neutral = false;
        assert_eq!(w.clause(&st, &lits, 0), 9);
        assert_eq!(w.clause(&st, &lits[..1], 0), 6);
        assert!(Weigher::new(Weights { ew: 1, ..Weights::default() }).neutral);
    }

    #[test]
    fn parameters_weigh_symbols_and_literals() {
        let mut st = Store::new();
        let lits = clause(&mut st);
        let w = |ws: Weights| Weigher::new(ws).clause(&st, &lits, 9);
        let d = Weights::default();
        // six symbols (p f a eps q a) and three variables (X X Y)
        assert_eq!(w(Weights { fw: 2, ..d }), 15);
        assert_eq!(w(Weights { vw: 0, ..d }), 6);
        assert_eq!(w(Weights { ew: 3, ..d }), 11);
        // p(..) weighs 6, ~q(a, Y) 3
        assert_eq!(w(Weights { pm: 15, ..d }), 12);
        assert_eq!(w(Weights { ml: 20, ..d }), 15);
        assert_eq!(w(Weights { pm: 5, ml: 20, ..d }), 9);
    }

    #[test]
    fn a_literal_under_a_unifier_weighs_its_instance() {
        let mut st = Store::new();
        let lits = clause(&mut st);
        let (g, b) = (st.sym("g", 1, false), st.sym("b", 0, false));
        let b = st.app(b, vec![]);
        let gb = st.app(g, vec![b]);
        // ~q(a, Y) with Y := g(b) (bank 1)
        let mut u = Unifier::default();
        u.reset(2, 1);
        let (x, y) = (st.var(0), st.var(1));
        assert!(u.unify(&st, y, 0, x, 1) && u.unify(&st, x, 1, gb, 1));
        let mut w = Weigher::new(Weights { fw: 2, pm: 30, ..Weights::default() });
        // 2 (q) + 2 (a) + 4 (g(b))
        assert_eq!(w.lit_under(&st, &u, lits[1].0, false, 0, 0), 8);
        // p(f(X, a), eps): 2 + 2 + 1 + 2 + (2 + 1), three times
        assert_eq!(w.lit_under(&st, &u, lits[0].0, true, 0, 0), 30);
    }
}
