//! Input clauses that a search may leave out before it starts: settings
//! of `eres` and `unit`, on the clauses they make of the input formulas.
//!
//! Leaving input clauses out needs no justification: a refutation of the
//! others refutes the input. Nor does it lose the refutation of a set of
//! first-order clauses (epsilon terms read as any other terms): a model of
//! the clauses left becomes one of those left out, as each technique says.
//! A search that leaves clauses out claims nothing more: when it stops
//! without a proof, it gives up.
//!
//! The clauses of εpic's own axioms (equality, the encoding of a
//! higher-order problem) and the definitions of a higher-order problem
//! stay (`fixed`), and count as the others do. Equality is never pure: it
//! cannot be read as true or false everywhere.

use crate::clausify::Lit;
use crate::store::{Store, SymId};
use rustc_hash::FxHashMap;

/// Is the predicate equality?
fn equality(st: &Store, p: SymId) -> bool {
    let s = &st.syms[p as usize];
    s.name == "=" && s.arity == 2
}

/// Pure predicates: a predicate that occurs with one sign only in the
/// clauses left can be read as true (if positive) or false everywhere,
/// which makes every clause with it true, so those clauses go. That may
/// leave another predicate with one sign only: this goes on until no
/// clause left has a pure predicate. `out[i]`: clause `i` is left out
/// (before, or now); `fixed[i]`: it stays. The number left out now.
pub fn pure(st: &Store, clauses: &[&[Lit]], fixed: &[bool], out: &mut [bool]) -> usize {
    // the occurrences of each predicate by sign, and its clauses
    let mut count: FxHashMap<(SymId, bool), usize> = FxHashMap::default();
    let mut with: FxHashMap<SymId, Vec<usize>> = FxHashMap::default();
    for (i, c) in clauses.iter().enumerate().filter(|&(i, _)| !out[i]) {
        for &(a, s) in c.iter() {
            let p = st.atoms[a as usize].pred;
            *count.entry((p, s)).or_default() += 1;
            with.entry(p).or_default().push(i);
        }
    }
    let one_sign = |p: SymId, count: &FxHashMap<(SymId, bool), usize>| {
        let n = |s: bool| count.get(&(p, s)).copied().unwrap_or(0);
        (n(true) == 0) != (n(false) == 0) && !equality(st, p)
    };
    let mut todo: Vec<SymId> = with.keys().copied().filter(|&p| one_sign(p, &count)).collect();
    todo.sort_unstable();
    let mut n = 0;
    while let Some(p) = todo.pop() {
        for &i in &with[&p] {
            if out[i] || fixed[i] {
                continue;
            }
            out[i] = true;
            n += 1;
            for &(a, s) in clauses[i] {
                let q = st.atoms[a as usize].pred;
                let c = count.get_mut(&(q, s)).expect("counted");
                *c -= 1;
                // q has one sign left: it is pure now
                if *c == 0 && one_sign(q, &count) {
                    todo.push(q);
                }
            }
        }
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Clauses of unary predicates on the constant `c`: `"p -q"` is
    /// `p(c) | ~q(c)`.
    fn clauses(st: &mut Store, cs: &[&str]) -> Vec<Vec<Lit>> {
        let c = st.sym("c", 0, false);
        let c = st.app(c, Vec::new());
        cs.iter()
            .map(|s| {
                s.split_whitespace()
                    .map(|l| {
                        let (name, sign) = l.strip_prefix('-').map_or((l, true), |n| (n, false));
                        let p = st.sym(name, 1, true);
                        (st.atom(p, vec![c]), sign)
                    })
                    .collect()
            })
            .collect()
    }

    /// The clauses that `f` leaves out of `cs` (see `clauses`).
    fn left_out(cs: &[&str], f: impl FnOnce(&mut Store, &[&[Lit]], &mut [bool]) -> usize) -> Vec<bool> {
        let mut st = Store::new();
        let cs = clauses(&mut st, cs);
        let refs: Vec<&[Lit]> = cs.iter().map(|c| &c[..]).collect();
        let mut out = vec![false; cs.len()];
        let n = f(&mut st, &refs, &mut out);
        assert_eq!(n, out.iter().filter(|&&x| x).count());
        out
    }

    #[test]
    fn pure_predicates_go_until_none_is_left() {
        // r is positive only; once its clause goes, q is negative only
        let cs = ["p -q", "q r", "-p", "p"];
        let free = [false; 4];
        assert_eq!(left_out(&cs, |st, cs, out| pure(st, cs, &free, out)), [true, true, false, false]);
        // a clause that stays is not left out, and keeps its predicates
        let fixed = [true, false, false, false];
        assert_eq!(left_out(&cs, |st, cs, out| pure(st, cs, &fixed, out)), [false, true, false, false]);
        let fixed = [false, true, false, false];
        assert_eq!(left_out(&cs, |st, cs, out| pure(st, cs, &fixed, out)), [false; 4]);
        // equality is never pure
        let mut st = Store::new();
        let (eq, c) = (st.sym("=", 2, true), st.sym("c", 0, false));
        let c = st.app(c, Vec::new());
        let a = st.atom(eq, vec![c, c]);
        let mut out = [false];
        assert_eq!(pure(&st, &[&[(a, true)]], &[false], &mut out), 0);
    }
}
