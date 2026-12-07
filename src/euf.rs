//! Equality on ground literals: congruence closure, and the lemmas that a
//! step of superposition or rewriting relies on.
//!
//! A lemma is a clause valid in logic with equality, such as
//! `a != b | ~p(a) | p(b)`. Variables and epsilon terms count as any other
//! terms (an epsilon symbol is a function of its parameters), so every
//! instance of a lemma is one as well.

use crate::clausify::Lit;
use crate::store::{Store, SymId, TermId, TermNode};
use rustc_hash::{FxHashMap, FxHashSet};

struct Closure {
    index: FxHashMap<TermId, usize>,
    /// The applications: term, symbol, arguments.
    apps: Vec<(usize, SymId, Vec<usize>)>,
    parent: Vec<usize>,
}

impl Closure {
    /// `opaque`: epsilon terms are constants.
    fn node(&mut self, st: &Store, t: TermId, opaque: bool) -> usize {
        if let Some(&i) = self.index.get(&t) {
            return i;
        }
        let mut app = None;
        if let TermNode::App(f, args) = &st.terms[t as usize].node
            && !args.is_empty()
            && !(opaque && st.eps_type_of_sym(*f).is_some())
        {
            app = Some((*f, args.iter().map(|&a| self.node(st, a, opaque)).collect()));
        }
        let i = self.parent.len();
        self.parent.push(i);
        self.index.insert(t, i);
        if let Some((f, args)) = app {
            self.apps.push((i, f, args));
        }
        i
    }

    fn find(&mut self, mut i: usize) -> usize {
        while self.parent[i] != i {
            self.parent[i] = self.parent[self.parent[i]];
            i = self.parent[i];
        }
        i
    }

    fn union(&mut self, i: usize, j: usize) -> bool {
        let (a, b) = (self.find(i), self.find(j));
        self.parent[a] = b;
        a != b
    }

    fn close(&mut self) {
        let apps = std::mem::take(&mut self.apps);
        loop {
            let mut sigs: FxHashMap<(SymId, Vec<usize>), usize> = FxHashMap::default();
            let mut changed = false;
            for (i, f, args) in &apps {
                let sig = (*f, args.iter().map(|&a| self.find(a)).collect());
                let first = *sigs.entry(sig).or_insert(*i);
                changed |= self.union(*i, first);
            }
            if !changed {
                break;
            }
        }
        self.apps = apps;
    }
}

fn refuted(st: &Store, eq: SymId, lits: &[Lit], opaque: bool) -> bool {
    let mut c = Closure { index: FxHashMap::default(), apps: Vec::new(), parent: Vec::new() };
    let atoms: Vec<(SymId, Vec<usize>, bool)> = lits
        .iter()
        .map(|&(a, s)| {
            let info = &st.atoms[a as usize];
            (info.pred, info.args.iter().map(|&t| c.node(st, t, opaque)).collect(), s)
        })
        .collect();
    let mut merged = false;
    for (p, args, s) in &atoms {
        if *p == eq && *s {
            merged |= c.union(args[0], args[1]);
        }
    }
    if merged {
        c.close();
    }
    let mut seen: FxHashSet<(SymId, Vec<usize>, bool)> = FxHashSet::default();
    for (p, args, s) in atoms {
        let args: Vec<usize> = args.into_iter().map(|a| c.find(a)).collect();
        if p == eq {
            if !s && args[0] == args[1] {
                return true;
            }
        } else {
            let other = (p, args, !s);
            if seen.contains(&other) {
                return true;
            }
            seen.insert((p, other.1, s));
        }
    }
    false
}

/// Do the literals contradict each other, in logic with equality? (`eq` is
/// the equality predicate.)
pub fn inconsistent(st: &Store, eq: SymId, lits: &[Lit]) -> bool {
    // rewriting inside the (often huge) epsilon terms is rarely needed
    refuted(st, eq, lits, true) || refuted(st, eq, lits, false)
}

/// Is the clause valid in logic with equality?
pub fn valid(st: &Store, eq: SymId, clause: &[Lit]) -> bool {
    let denied: Vec<Lit> = clause.iter().map(|&(a, s)| (a, !s)).collect();
    inconsistent(st, eq, &denied)
}

/// The valid clauses with which `conclusion` follows propositionally from
/// the clauses `premises`; `None` if it does not follow.
pub fn lemmas(
    st: &Store,
    eq: SymId,
    conclusion: &[Lit],
    mut premises: Vec<Vec<Lit>>,
) -> Option<Vec<Vec<Lit>>> {
    premises.sort_by_key(Vec::len);
    let mut now: Vec<Lit> = conclusion.iter().map(|&(a, s)| (a, !s)).collect();
    let mut cores = Vec::new();
    if inconsistent(st, eq, &now) {
        conflict(st, eq, &now, &mut cores);
    } else if !split(st, eq, &premises, &mut now, &mut cores) {
        return None;
    }
    Some(
        cores
            .into_iter()
            .filter(|c| !c.iter().any(|&(a, s)| c.contains(&(a, !s))))
            .map(|c| c.into_iter().map(|(a, s)| (a, !s)).collect())
            .collect(),
    )
}

/// Does every choice of a literal of each clause contradict `now`? `cores`
/// gets the contradictions.
fn split(st: &Store, eq: SymId, clauses: &[Vec<Lit>], now: &mut Vec<Lit>, cores: &mut Vec<Vec<Lit>>) -> bool {
    let Some((first, rest)) = clauses.split_first() else { return false };
    for &l in first {
        now.push(l);
        let ok = if cores.iter().any(|c| c.iter().all(|x| now.contains(x))) {
            true
        } else if inconsistent(st, eq, now) {
            conflict(st, eq, now, cores);
            true
        } else {
            split(st, eq, rest, now, cores)
        };
        now.pop();
        if !ok {
            return false;
        }
    }
    true
}

/// A minimal contradiction among `now`, added to `cores`.
fn conflict(st: &Store, eq: SymId, now: &[Lit], cores: &mut Vec<Vec<Lit>>) {
    // a propositional one needs no lemma
    if let Some(&(a, s)) = now.iter().find(|&&(a, s)| now.contains(&(a, !s))) {
        cores.push(vec![(a, s), (a, !s)]);
        return;
    }
    let mut core = now.to_vec();
    let mut i = 0;
    while i < core.len() {
        let l = core.remove(i);
        if !inconsistent(st, eq, &core) {
            core.insert(i, l);
            i += 1;
        }
    }
    cores.push(core);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn congruence_and_lemmas() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let p = st.sym("p", 1, true);
        let f = st.sym("f", 1, false);
        let [a, b] = ["a", "b"].map(|n| {
            let s = st.sym(n, 0, false);
            st.app(s, vec![])
        });
        let (fa, fb) = (st.app(f, vec![a]), st.app(f, vec![b]));
        let ab = st.atom(eq, vec![a, b]);
        let fba = st.atom(eq, vec![fb, fa]);
        let (pa, pb) = (st.atom(p, vec![fa]), st.atom(p, vec![fb]));
        assert!(valid(&st, eq, &[(ab, false), (fba, true)]));
        assert!(!valid(&st, eq, &[(fba, false), (ab, true)]));
        assert!(valid(&st, eq, &[(ab, false), (pa, false), (pb, true)]));
        // a = b | p(f(b)) and p(f(a)) give p(f(b))
        let ls = lemmas(&st, eq, &[(pb, true)], vec![vec![(ab, true), (pb, true)], vec![(pa, true)]]);
        let ls = ls.unwrap();
        assert!(ls.len() == 1 && valid(&st, eq, &ls[0]));
        assert!(lemmas(&st, eq, &[(pb, true)], vec![vec![(pa, true)]]).is_none());
    }
}
