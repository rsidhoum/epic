//! Input clauses that a search may leave out before it starts: settings
//! of `eres` and `unit`, on the clauses they make of the input formulas:
//! those with a pure predicate, the blocked ones, those that the semantic
//! filter takes out.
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
//! stay (`fixed`), and count as the others do. The argument needs every
//! clause of the search to be there from the start: a search that makes
//! definitions as it goes (lambda terms in `eres:pattern`) leaves nothing
//! out. Equality cannot be read as
//! true or false at will: it is never pure, never blocks a clause, and is
//! never read as false by the filter.

use crate::clausify::Lit;
use crate::store::{Store, SymId};
use crate::under::{resolve_atom, unify_atoms};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

/// Is the predicate equality?
pub fn equality(st: &Store, p: SymId) -> bool {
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

/// A literal that may block its clause, waiting in the queue of `blocked`:
/// clause, literal, the next partner to try, and the partners left.
struct Candidate {
    clause: usize,
    lit: usize,
    next: usize,
    left: usize,
}

/// Blocked clauses (Kiesl, Suda, Seidl, Tompits and Biere, 2017), found as
/// Vampire finds them: a clause `C` is blocked by its literal `L` when
/// every resolvent of `C` on `L` with another clause left, on a literal of
/// the opposite sign, is a tautology. A model of the other clauses in
/// which an instance of `C` is false becomes one of `C` when that
/// instance of `L` is flipped: an instance of another clause that the
/// flip could make false resolves with `C` into a tautology, so another
/// of its literals is true. Leaving `C` out may block others. Equality
/// literals neither block nor are partners: equality is not a predicate
/// to flip, so this is for problems without equality or with its axioms.
/// The literals with the fewest partners are tried first; one that fails
/// on a partner waits until that partner's clause is left out.
pub fn blocked(st: &mut Store, clauses: &[&[Lit]], fixed: &[bool], out: &mut [bool]) -> usize {
    // the literals of the clauses left, by predicate and sign
    let mut occurs: FxHashMap<(SymId, bool), Vec<(usize, usize)>> = FxHashMap::default();
    for (i, c) in clauses.iter().enumerate().filter(|&(i, _)| !out[i]) {
        for (j, &(a, s)) in c.iter().enumerate() {
            let p = st.atoms[a as usize].pred;
            if !equality(st, p) {
                occurs.entry((p, s)).or_default().push((i, j));
            }
        }
    }
    let nvars: Vec<usize> = clauses.iter().map(|c| vars(st, c)).collect();
    let key = |st: &Store, (i, j): (usize, usize)| {
        let (a, s) = clauses[i][j];
        (st.atoms[a as usize].pred, !s)
    };
    let partners = |st: &Store, x| occurs.get(&key(st, x)).map_or(0, |v| v.len());
    let mut cands: Vec<Candidate> = Vec::new();
    for x in occurs.values().flatten().filter(|x| !fixed[x.0]) {
        cands.push(Candidate { clause: x.0, lit: x.1, next: 0, left: partners(st, *x) });
    }
    cands.sort_by_key(|c| (c.clause, c.lit));
    let mut queue: BinaryHeap<Reverse<(usize, usize)>> =
        (0..cands.len()).map(|k| Reverse((cands[k].left, k))).collect();
    // per clause, the candidates that wait until it is left out
    let mut waiting: Vec<Vec<usize>> = vec![Vec::new(); clauses.len()];
    let mut u = Unifier::default();
    let mut n = 0;
    'next: while let Some(Reverse((_, k))) = queue.pop() {
        let (c, i) = (cands[k].clause, cands[k].lit);
        if out[c] {
            continue;
        }
        let others = occurs.get(&key(st, (c, i))).map_or(&[][..], |v| &v[..]);
        for (m, &(d, j)) in others.iter().enumerate().skip(cands[k].next) {
            if d == c || out[d] {
                continue;
            }
            if !resolves_to_tautology(st, &mut u, (clauses[c], i, nvars[c]), (clauses[d], j, nvars[d])) {
                cands[k].next = m + 1;
                cands[k].left = others.len() - m - 1;
                waiting[d].push(k);
                continue 'next;
            }
        }
        out[c] = true;
        n += 1;
        for k in std::mem::take(&mut waiting[c]) {
            queue.push(Reverse((cands[k].left, k)));
        }
    }
    n
}

/// The semantic filter of iProver, on top symbols: every predicate is
/// read as false, but those that a clause kept needs true. A clause with
/// a negative literal of a predicate read as false is true; one without
/// is kept, and the predicates of its positive literals are no longer
/// read as false, which may keep others. The clauses true at the end go:
/// with the predicates read as false made false, a model of the clauses
/// kept, which have none of them, is one of those left out. Equality is
/// never read as false; the clauses that stay (`fixed`) are kept first.
pub fn semantic(st: &Store, clauses: &[&[Lit]], fixed: &[bool], out: &mut [bool]) -> usize {
    // per clause left, the predicates of its negative literals still read
    // as false; per predicate, the clauses with it negative
    let mut waits = vec![0usize; clauses.len()];
    let mut negative: FxHashMap<SymId, Vec<usize>> = FxHashMap::default();
    for (i, c) in clauses.iter().enumerate().filter(|&(i, _)| !out[i]) {
        let mut preds: Vec<SymId> = c.iter().filter(|l| !l.1).map(|l| st.atoms[l.0 as usize].pred).collect();
        preds.retain(|&p| !equality(st, p));
        preds.sort_unstable();
        preds.dedup();
        waits[i] = preds.len();
        for p in preds {
            negative.entry(p).or_default().push(i);
        }
    }
    let mut kept = vec![false; clauses.len()];
    let mut needed: FxHashSet<SymId> = FxHashSet::default();
    let mut todo: Vec<SymId> = Vec::new();
    let mut keep = |i: usize, kept: &mut [bool], todo: &mut Vec<SymId>| {
        kept[i] = true;
        for &(a, s) in clauses[i] {
            let p = st.atoms[a as usize].pred;
            if s && needed.insert(p) {
                todo.push(p);
            }
        }
    };
    for i in (0..clauses.len()).filter(|&i| !out[i] && (fixed[i] || waits[i] == 0)) {
        keep(i, &mut kept, &mut todo);
    }
    while let Some(p) = todo.pop() {
        for &i in negative.get(&p).map_or(&[][..], |v| &v[..]) {
            waits[i] -= 1;
            if waits[i] == 0 && !kept[i] {
                keep(i, &mut kept, &mut todo);
            }
        }
    }
    let mut n = 0;
    for (o, k) in out.iter_mut().zip(kept) {
        if !*o && !k {
            *o = true;
            n += 1;
        }
    }
    n
}

/// The number of variables of a clause over the variables `0..n`.
fn vars(st: &Store, c: &[Lit]) -> usize {
    let mut n = 0;
    for &(a, _) in c {
        st.atoms[a as usize].args.iter().for_each(|&t| st.max_var(t, &mut n));
    }
    n as usize
}

/// Is every resolvent of clause `c` on its literal `i` with clause `d` on
/// its literal `j` a tautology (true if there is none)? Each clause with
/// its number of variables. As Vampire checks it: under the unifier `s`
/// of the two literals, `c s` or `d s` is a tautology, or a literal of
/// `d s` other than `j` is the complement of one of `c s` that cannot be
/// literal `i` (it does not unify with the complement of `i s`).
fn resolves_to_tautology(
    st: &mut Store,
    u: &mut Unifier,
    c: (&[Lit], usize, usize),
    d: (&[Lit], usize, usize),
) -> bool {
    let ((c, i, nc), (d, j, nd)) = (c, d);
    u.reset(nc, nd);
    if !unify_atoms(st, u, c[i].0, 0, d[j].0, 1) {
        return true;
    }
    let (mut names, mut memo) = (FxHashMap::default(), FxHashMap::default());
    let mut cs: FxHashSet<Lit> = FxHashSet::default();
    let mut li = c[i];
    for (k, &(a, s)) in c.iter().enumerate() {
        let x = resolve_atom(st, u, a, 0, &mut names, &mut memo);
        if cs.contains(&(x, !s)) {
            return true;
        }
        cs.insert((x, s));
        if k == i {
            li = (x, s);
        }
    }
    let ds: Vec<Lit> =
        d.iter().map(|&(a, s)| (resolve_atom(st, u, a, 1, &mut names, &mut memo), s)).collect();
    let mut seen: FxHashSet<Lit> = FxHashSet::default();
    let mut v = Unifier::default();
    for (k, &(x, s)) in ds.iter().enumerate() {
        if seen.contains(&(x, !s)) {
            return true;
        }
        seen.insert((x, s));
        if k != j && cs.contains(&(x, !s)) {
            // the complement of `i s` may become that literal
            v.reset(names.len(), 0);
            if !unify_atoms(st, &mut v, li.0, 0, x, 0) {
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::TermId;

    /// A unary term: `X` (a variable: capitals, numbered in `vars` in the
    /// order they come), `a`, `f(t)`.
    fn term(st: &mut Store, t: &str, vars: &mut Vec<String>) -> TermId {
        if t.starts_with(char::is_uppercase) {
            let v = vars.iter().position(|x| x == t).unwrap_or_else(|| {
                vars.push(t.to_string());
                vars.len() - 1
            });
            return st.var(v as u32);
        }
        match t.split_once('(') {
            Some((f, rest)) => {
                let arg = term(st, &rest[..rest.len() - 1], vars);
                let f = st.sym(f, 1, false);
                st.app(f, vec![arg])
            }
            None => {
                let a = st.sym(t, 0, false);
                st.app(a, Vec::new())
            }
        }
    }

    /// Clauses of unary predicates: `"p(X) -q"` is `p(X) | ~q(c)`.
    fn clauses(st: &mut Store, cs: &[&str]) -> Vec<Vec<Lit>> {
        let mut out = Vec::new();
        for c in cs {
            let mut vars = Vec::new();
            let mut lits = Vec::new();
            for l in c.split_whitespace() {
                let (l, sign) = l.strip_prefix('-').map_or((l, true), |n| (n, false));
                let (name, arg) = l.split_once('(').map_or((l, "c"), |(p, a)| (p, &a[..a.len() - 1]));
                let arg = term(st, arg, &mut vars);
                let p = st.sym(name, 1, true);
                lits.push((st.atom(p, vec![arg]), sign));
            }
            out.push(lits);
        }
        out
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

    fn bce(cs: &[&str]) -> Vec<bool> {
        let free = vec![false; cs.len()];
        left_out(cs, |st, cs, out| blocked(st, cs, &free, out))
    }

    #[test]
    fn blocked_clauses_go() {
        // the resolvent of the first two on p is ~q(a) | q(a), on q
        // ~p(a) | p(a)
        assert_eq!(bce(&["p(X) -q(X)", "-p(a) q(a)", "r", "-r"]), [true, true, false, false]);
        // a pure literal has no partner: it blocks its clause
        assert_eq!(bce(&["p -q", "q", "-q"]), [true, false, false]);
        // resolvents ~q(a) and p(a): nothing is blocked
        assert_eq!(bce(&["p(X) -q(X)", "-p(a)", "q(a)"]), [false; 3]);
        // s(f(X)) unifies with no partner but the clause's own ~s(X)
        assert_eq!(bce(&["-s(X) s(f(X))", "-s(k)", "s(k)"]), [true, false, false]);
        // under Y := a the partner's ~p(a) is the complement of p(a), the
        // literal resolved on, which the resolvent q(b) | ~p(a) lacks
        let mut st = Store::new();
        let cs = clauses(&mut st, &["p(a) q(b)", "-p(Y) -p(a)"]);
        let mut u = Unifier::default();
        assert!(!resolves_to_tautology(&mut st, &mut u, (&cs[0], 0, 0), (&cs[1], 0, 1)));
        assert_eq!(bce(&["p(a) q(b)", "-p(Y) -p(a)", "-q(b)"]), [false; 3]);
    }

    #[test]
    fn the_filter_keeps_what_the_facts_reach() {
        let semf = |cs: &[&str], fixed: &[bool]| left_out(cs, |st, cs, out| semantic(st, cs, fixed, out));
        // p, then q, then r are needed true; s never is
        let cs = ["-p q", "-q r", "-s t", "p", "-r"];
        assert_eq!(semf(&cs, &[false; 5]), [false, false, true, false, false]);
        // a clause that stays is kept: t is needed true
        assert_eq!(semf(&["-s t", "-t"], &[false, false]), [true, true]);
        assert_eq!(semf(&["-s t", "-t"], &[true, false]), [false, false]);
        // a negative equation does not wait: p is needed true
        let mut st = Store::new();
        let cs = clauses(&mut st, &["p", "-p"]);
        let (eq, c) = (st.sym("=", 2, true), st.sym("c", 0, false));
        let c = st.app(c, Vec::new());
        let e = st.atom(eq, vec![c, c]);
        let all: [&[Lit]; 2] = [&[(e, false), cs[0][0]], &cs[1]];
        let mut out = [false; 2];
        assert_eq!(semantic(&st, &all, &[false; 2], &mut out), 0);
    }
}
