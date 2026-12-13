//! Clauses that hold modulo associativity and commutativity (`ac`), as
//! E's AC handling and iProver's AC joinability: with native equality,
//! the input unit clauses that state `f(X,Y) = f(Y,X)` or
//! `f(f(X,Y),Z) = f(X,f(Y,Z))` make `f` commutative or associative, and a
//! new clause with a positive equation whose sides are equal modulo those
//! laws (the arguments of nested associative symbols gathered, those of
//! commutative ones sorted) follows from them, and goes. It is only
//! deleted, so it needs no justification. As iProver does, the laws
//! themselves are kept, whatever their origin: the commutativity and the
//! associativity of `f`, and its left commutativity
//! `f(X,f(Y,Z)) = f(Y,f(X,Z))`, which ordered rewriting needs with them
//! to join the terms equal modulo AC.

use super::*;
use crate::store::TermNode;

/// The symbols that input unit clauses state commutative, or associative.
#[derive(Default)]
pub(super) struct Ac {
    comm: FxHashSet<SymId>,
    assoc: FxHashSet<SymId>,
}

/// A law of a binary symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Law {
    /// `f(X,Y) = f(Y,X)`.
    Comm,
    /// `f(f(X,Y),Z) = f(X,f(Y,Z))`.
    Assoc,
    /// `f(X,f(Y,Z)) = f(Y,f(X,Z))`.
    LeftComm,
}

/// A term modulo the laws: the arguments of nested associative symbols
/// gathered under one node, those of commutative symbols sorted.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Norm {
    Var(u32),
    App(SymId, Vec<Norm>),
}

/// The law of `f` that the clause states, its variables named anyhow,
/// either side first, if it is a unit clause that states one.
fn law(st: &Store, eq: SymId, lits: &[Lit]) -> Option<(Law, SymId)> {
    let [(a, true)] = lits else { return None };
    let info = &st.atoms[*a as usize];
    if info.pred != eq {
        return None;
    }
    let (l, r) = (info.args[0], info.args[1]);
    law_of(st, l, r).or_else(|| law_of(st, r, l))
}

/// The law that `l = r` states, `l` the side written first in `Law`.
fn law_of(st: &Store, l: TermId, r: TermId) -> Option<(Law, SymId)> {
    let TermNode::App(f, _) = st.terms[l as usize].node else { return None };
    let bin = |t: TermId| match &st.terms[t as usize].node {
        TermNode::App(g, args) if *g == f && args.len() == 2 => Some((args[0], args[1])),
        _ => None,
    };
    let vars = |xs: [TermId; 3]| {
        xs.iter().all(|&x| st.is_var(x).is_some()) && xs[0] != xs[1] && xs[1] != xs[2] && xs[0] != xs[2]
    };
    let ((l1, l2), (r1, r2)) = (bin(l)?, bin(r)?);
    if st.is_var(l1).is_some() && st.is_var(l2).is_some() && l1 != l2 && (r1, r2) == (l2, l1) {
        return Some((Law::Comm, f));
    }
    // f(f(x,y),z) = f(x,f(y,z))
    if let (Some((x, y)), Some((y2, z2))) = (bin(l1), bin(r2))
        && vars([x, y, l2])
        && (r1, y2, z2) == (x, y, l2)
    {
        return Some((Law::Assoc, f));
    }
    // f(x,f(y,z)) = f(y,f(x,z))
    if let (Some((y, z)), Some((x2, z2))) = (bin(l2), bin(r2))
        && vars([l1, y, z])
        && (r1, x2, z2) == (y, l1, z)
    {
        return Some((Law::LeftComm, f));
    }
    None
}

impl Ac {
    /// The symbols that the input clauses state commutative or
    /// associative; `None` if there are none.
    pub(super) fn of_inputs<'a>(
        st: &Store,
        eq: SymId,
        inputs: impl Iterator<Item = &'a [Lit]>,
    ) -> Option<Ac> {
        let mut ac = Ac::default();
        for lits in inputs {
            match law(st, eq, lits) {
                Some((Law::Comm, f)) => {
                    ac.comm.insert(f);
                }
                Some((Law::Assoc, f)) => {
                    ac.assoc.insert(f);
                }
                _ => {}
            }
        }
        (!ac.comm.is_empty() || !ac.assoc.is_empty()).then_some(ac)
    }

    /// Does the clause hold modulo the laws, and is it not one of them?
    pub(super) fn holds(&self, st: &Store, eq: SymId, lits: &[Lit]) -> bool {
        if law(st, eq, lits).is_some() {
            return false;
        }
        lits.iter().any(|&(a, s)| {
            let info = &st.atoms[a as usize];
            if !s || info.pred != eq {
                return false;
            }
            let (l, r) = (info.args[0], info.args[1]);
            // equal terms modulo the laws have the same symbols
            st.terms[l as usize].size == st.terms[r as usize].size && self.norm(st, l) == self.norm(st, r)
        })
    }

    fn norm(&self, st: &Store, t: TermId) -> Norm {
        match &st.terms[t as usize].node {
            TermNode::Var(v) => Norm::Var(*v),
            TermNode::App(f, args) => {
                let mut xs = Vec::new();
                if self.assoc.contains(f) {
                    self.gather(st, *f, t, &mut xs);
                } else {
                    xs = args.iter().map(|&a| self.norm(st, a)).collect();
                }
                if self.comm.contains(f) {
                    xs.sort_unstable();
                }
                Norm::App(*f, xs)
            }
        }
    }

    /// The arguments of the nested applications of `f` from `t`, in order,
    /// in normal form.
    fn gather(&self, st: &Store, f: SymId, t: TermId, out: &mut Vec<Norm>) {
        match &st.terms[t as usize].node {
            TermNode::App(g, args) if *g == f && args.len() == 2 => {
                self.gather(st, f, args[0], out);
                self.gather(st, f, args[1], out);
            }
            _ => out.push(self.norm(st, t)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `f` associative and commutative, `g` commutative, `h` associative.
    #[test]
    fn equal_modulo_the_laws() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let [f, g, h] = ["f", "g", "h"].map(|n| st.sym(n, 2, false));
        let [a, b, c] = ["a", "b", "c"].map(|n| {
            let s = st.sym(n, 0, false);
            st.app(s, vec![])
        });
        let [x, y, z] = [0, 1, 2].map(|v| st.var(v));
        let eqn = |st: &mut Store, l, r| vec![(st.atom(eq, vec![l, r]), true)];
        let comm = |st: &mut Store, f| {
            let (l, r) = (st.app(f, vec![x, y]), st.app(f, vec![y, x]));
            eqn(st, l, r)
        };
        let assoc = |st: &mut Store, f| {
            let (fxy, fyz) = (st.app(f, vec![x, y]), st.app(f, vec![y, z]));
            let (l, r) = (st.app(f, vec![fxy, z]), st.app(f, vec![x, fyz]));
            eqn(st, r, l)
        };
        let inputs = [comm(&mut st, f), assoc(&mut st, f), comm(&mut st, g), assoc(&mut st, h)];
        let ac = Ac::of_inputs(&st, eq, inputs.iter().map(Vec::as_slice)).unwrap();
        // the laws are kept, left commutativity too
        for lits in &inputs {
            assert!(!ac.holds(&st, eq, lits));
        }
        let (fyz, fxz) = (st.app(f, vec![y, z]), st.app(f, vec![x, z]));
        let (l, r) = (st.app(f, vec![x, fyz]), st.app(f, vec![y, fxz]));
        let left = eqn(&mut st, l, r);
        assert_eq!(law(&st, eq, &left), Some((Law::LeftComm, f)));
        assert!(!ac.holds(&st, eq, &left));
        // p(a) | f(a,f(b,c)) = f(c,f(a,b))
        let p = st.sym("p", 1, true);
        let (fbc, fab) = (st.app(f, vec![b, c]), st.app(f, vec![a, b]));
        let (l, r) = (st.app(f, vec![a, fbc]), st.app(f, vec![c, fab]));
        let mut lits = vec![(st.atom(p, vec![a]), true)];
        lits.extend(eqn(&mut st, l, r));
        assert!(ac.holds(&st, eq, &lits));
        // under g, commutative only: g(f(b,a),c) = g(c,f(a,b))
        let fba = st.app(f, vec![b, a]);
        let (l, r) = (st.app(g, vec![fba, c]), st.app(g, vec![c, fab]));
        let clause = eqn(&mut st, l, r);
        assert!(ac.holds(&st, eq, &clause));
        // g is not associative, h not commutative
        let (gab, gbc) = (st.app(g, vec![a, b]), st.app(g, vec![b, c]));
        let (l, r) = (st.app(g, vec![gab, c]), st.app(g, vec![a, gbc]));
        let clause = eqn(&mut st, l, r);
        assert!(!ac.holds(&st, eq, &clause));
        let (hab, hbc, hba) = (st.app(h, vec![a, b]), st.app(h, vec![b, c]), st.app(h, vec![b, a]));
        let (l, r) = (st.app(h, vec![hab, c]), st.app(h, vec![a, hbc]));
        let clause = eqn(&mut st, l, r);
        assert!(ac.holds(&st, eq, &clause));
        let clause = eqn(&mut st, hab, hba);
        assert!(!ac.holds(&st, eq, &clause));
        // a negative equation does not hold
        let (l, r) = (st.app(f, vec![a, fbc]), st.app(f, vec![c, fab]));
        let neg = vec![(st.atom(eq, vec![l, r]), false)];
        assert!(!ac.holds(&st, eq, &neg));
    }
}
