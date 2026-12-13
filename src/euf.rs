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
    } else {
        let clauses: Vec<&[Lit]> = premises.iter().map(Vec::as_slice).collect();
        let mut set = now.iter().copied().collect();
        if !split(st, eq, &clauses, &mut now, &mut set, &mut cores) {
            return None;
        }
    }
    Some(
        cores
            .into_iter()
            .filter(|c| !c.iter().any(|&(a, s)| c.contains(&(a, !s))))
            .map(|c| c.into_iter().map(|(a, s)| (a, !s)).collect())
            .collect(),
    )
}

/// Does every choice of a literal of each clause contradict `now` (whose
/// literals `set` holds)? `cores` gets the contradictions. As in unit
/// propagation: a clause with a literal in `now` needs no choice (that
/// literal adds nothing to `now`); a literal whose complement is in `now`
/// is a contradiction that needs no lemma; and the first clause left with
/// at most one other literal goes first. A refutation by unit propagation,
/// as the many premises of global subsumption, then gives one branch per
/// clause, not one per choice of a literal of each.
fn split(
    st: &Store,
    eq: SymId,
    clauses: &[&[Lit]],
    now: &mut Vec<Lit>,
    set: &mut FxHashSet<Lit>,
    cores: &mut Vec<Vec<Lit>>,
) -> bool {
    let mut open: Vec<&[Lit]> =
        clauses.iter().copied().filter(|c| !c.iter().any(|l| set.contains(l))).collect();
    if open.is_empty() {
        return false;
    }
    let free = |c: &[Lit]| c.iter().filter(|&&(a, s)| !set.contains(&(a, !s))).nth(1).is_none();
    let k = open.iter().position(|c| free(c)).unwrap_or(0);
    let first = open.remove(k);
    for &(a, s) in first {
        if set.contains(&(a, !s)) {
            continue;
        }
        now.push((a, s));
        set.insert((a, s));
        let ok = if cores.iter().any(|c| c.iter().all(|x| set.contains(x))) {
            true
        } else if inconsistent(st, eq, now) {
            conflict(st, eq, now, cores);
            true
        } else {
            split(st, eq, &open, now, set, cores)
        };
        now.pop();
        set.remove(&(a, s));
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

/// The literals, or some of them, if they contradict each other.
pub fn core(st: &Store, eq: SymId, lits: &[Lit]) -> Option<Vec<Lit>> {
    if !inconsistent(st, eq, lits) {
        return None;
    }
    if lits.len() > MAX_MINIMIZE {
        return Some(lits.to_vec());
    }
    let mut cores = Vec::new();
    conflict(st, eq, lits, &mut cores);
    cores.pop()
}

/// The most literals of a contradiction to be made minimal.
const MAX_MINIMIZE: usize = 30;

/// The most contradictions that `conflicts` finds.
const MAX_CONFLICTS: usize = 64;

/// Why two nodes are equal.
#[derive(Clone, Copy)]
enum Reason {
    Equation(usize),
    /// Applications with equal arguments.
    Congruence,
}

/// Congruence closure that explains itself (after R. Nieuwenhuis and A.
/// Oliveras, "Proof-Producing Congruence Closure", RTA 2005).
struct Explained {
    index: FxHashMap<TermId, usize>,
    apps: Vec<Option<(SymId, Vec<usize>)>>,
    class: Vec<usize>,
    members: Vec<Vec<usize>>,
    /// Per class, the applications with an argument in it.
    uses: Vec<Vec<usize>>,
    sigs: FxHashMap<(SymId, Vec<usize>), usize>,
    /// The forest of the equalities used.
    why: Vec<Option<(usize, Reason)>>,
    pending: Vec<(usize, usize, Reason)>,
}

impl Explained {
    fn node(&mut self, st: &Store, t: TermId) -> usize {
        if let Some(&i) = self.index.get(&t) {
            return i;
        }
        let app = match &st.terms[t as usize].node {
            TermNode::App(f, args) if !args.is_empty() => {
                Some((*f, args.iter().map(|&a| self.node(st, a)).collect::<Vec<usize>>()))
            }
            _ => None,
        };
        let i = self.class.len();
        self.index.insert(t, i);
        self.class.push(i);
        self.members.push(vec![i]);
        self.uses.push(Vec::new());
        self.why.push(None);
        if let Some((f, args)) = &app {
            // distinct terms: no two have the same signature yet
            self.sigs.insert((*f, args.clone()), i);
            for (k, &a) in args.iter().enumerate() {
                if !args[..k].contains(&a) {
                    self.uses[a].push(i);
                }
            }
        }
        self.apps.push(app);
        i
    }

    fn classes(&self, args: &[usize]) -> Vec<usize> {
        args.iter().map(|&a| self.class[a]).collect()
    }

    fn merge(&mut self) {
        while let Some((i, j, reason)) = self.pending.pop() {
            let (mut a, mut b, mut i, mut j) = (self.class[i], self.class[j], i, j);
            if a == b {
                continue;
            }
            if self.members[a].len() + self.uses[a].len() > self.members[b].len() + self.uses[b].len() {
                std::mem::swap(&mut a, &mut b);
                std::mem::swap(&mut i, &mut j);
            }
            // `i` becomes the root of its tree, and a child of `j`
            let (mut x, mut edge) = (i, Some((j, reason)));
            while let Some((p, r)) = edge {
                let old = self.why[x].replace((p, r));
                edge = old.map(|(_, r)| (x, r));
                x = old.map_or(x, |(p, _)| p);
            }
            for m in std::mem::take(&mut self.members[a]) {
                self.class[m] = b;
                self.members[b].push(m);
            }
            for u in std::mem::take(&mut self.uses[a]) {
                if let Some((f, args)) = &self.apps[u] {
                    let sig = (*f, self.classes(args));
                    match self.sigs.get(&sig) {
                        Some(&v) if v != u => self.pending.push((u, v, Reason::Congruence)),
                        _ => {
                            self.sigs.insert(sig, u);
                        }
                    }
                }
                self.uses[b].push(u);
            }
        }
    }

    /// The equations (by number) that make the pairs equal.
    fn explain(&self, mut todo: Vec<(usize, usize)>) -> Vec<usize> {
        let mut out = FxHashSet::default();
        let mut seen = FxHashSet::default();
        while let Some((i, j)) = todo.pop() {
            if i == j || !seen.insert((i.min(j), i.max(j))) {
                continue;
            }
            let path = |mut x: usize| {
                let mut p = vec![x];
                while let Some((y, _)) = self.why[x] {
                    p.push(y);
                    x = y;
                }
                p
            };
            let (mut p, mut q) = (path(i), path(j));
            // up to where the paths meet
            while p.len() > 1 && q.len() > 1 && p[p.len() - 2] == q[q.len() - 2] {
                p.pop();
                q.pop();
            }
            p.pop();
            q.pop();
            for x in p.into_iter().chain(q) {
                match self.why[x] {
                    Some((_, Reason::Equation(e))) => {
                        out.insert(e);
                    }
                    Some((y, Reason::Congruence)) => {
                        if let (Some((_, xs)), Some((_, ys))) = (&self.apps[x], &self.apps[y]) {
                            todo.extend(xs.iter().copied().zip(ys.iter().copied()));
                        }
                    }
                    None => {}
                }
            }
        }
        out.into_iter().collect()
    }
}

/// Contradictions, in logic with equality, among the ground literals.
pub fn conflicts(st: &Store, eq: SymId, lits: &[Lit]) -> Vec<Vec<Lit>> {
    let equation = |&(a, _): &Lit| st.atoms[a as usize].pred == eq;
    if !lits.iter().any(equation) {
        return Vec::new();
    }
    let mut c = Explained {
        index: FxHashMap::default(),
        apps: Vec::new(),
        class: Vec::new(),
        members: Vec::new(),
        uses: Vec::new(),
        sigs: FxHashMap::default(),
        why: Vec::new(),
        pending: Vec::new(),
    };
    let nodes: Vec<Vec<usize>> = lits
        .iter()
        .map(|&(a, _)| st.atoms[a as usize].args.iter().map(|&t| c.node(st, t)).collect())
        .collect();
    for (k, l) in lits.iter().enumerate().rev() {
        if equation(l) && l.1 {
            c.pending.push((nodes[k][0], nodes[k][1], Reason::Equation(k)));
        }
    }
    c.merge();
    let mut out: Vec<Vec<Lit>> = Vec::new();
    let mut first: FxHashMap<(SymId, Vec<usize>), usize> = FxHashMap::default();
    for (k, l) in lits.iter().enumerate() {
        let (pairs, mut core) = if equation(l) {
            if l.1 || c.class[nodes[k][0]] != c.class[nodes[k][1]] {
                continue;
            }
            (vec![(nodes[k][0], nodes[k][1])], vec![k])
        } else {
            let sig = (st.atoms[l.0 as usize].pred, c.classes(&nodes[k]));
            let j = *first.entry(sig).or_insert(k);
            if lits[j].1 == l.1 {
                continue;
            }
            (nodes[j].iter().copied().zip(nodes[k].iter().copied()).collect(), vec![j, k])
        };
        core.extend(c.explain(pairs));
        core.sort_unstable();
        core.dedup();
        out.push(core.into_iter().map(|i| lits[i]).collect());
        if out.len() == MAX_CONFLICTS {
            break;
        }
    }
    out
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

    /// Eight chains of ten atoms from `~p`, each ending in `q_j(f(b))`,
    /// against `~q_1(c) | .. | ~q_8(c)` and `f(b) = c`: one lemma per
    /// chain, found by propagation. The last links of all chains come
    /// first, so that a choice of a literal of each premise in turn
    /// would make about 10^8 branches.
    #[test]
    fn lemmas_of_a_refutation_by_propagation() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let f = st.sym("f", 1, false);
        let [b, c] = ["b", "c"].map(|n| {
            let s = st.sym(n, 0, false);
            st.app(s, vec![])
        });
        let fb = st.app(f, vec![b]);
        let ps = st.sym("p", 0, true);
        let p = st.atom(ps, vec![]);
        let mut premises = vec![vec![(st.atom(eq, vec![fb, c]), true)], vec![(p, false)]];
        let (mut links, mut last) = (vec![Vec::new(); 10], Vec::new());
        for j in 0..8 {
            let q = st.sym(&format!("q{j}"), 1, true);
            let mut prev = p;
            for (i, link) in links.iter_mut().enumerate().take(9) {
                let s = st.sym(&format!("a{j}_{i}"), 0, true);
                let a = st.atom(s, vec![]);
                link.push(vec![(prev, i == 0), (a, true)]);
                prev = a;
            }
            links[9].push(vec![(prev, false), (st.atom(q, vec![fb]), true)]);
            last.push((st.atom(q, vec![c]), false));
        }
        premises.extend(links.into_iter().rev().flatten());
        premises.push(last);
        let ls = lemmas(&st, eq, &[], premises).unwrap();
        assert!(ls.len() == 8 && ls.iter().all(|l| valid(&st, eq, l)));
    }

    #[test]
    fn explained_conflicts() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let p = st.sym("p", 1, true);
        let f = st.sym("f", 1, false);
        let [a, b, c] = ["a", "b", "c"].map(|n| {
            let s = st.sym(n, 0, false);
            st.app(s, vec![])
        });
        let (fa, fc) = (st.app(f, vec![a]), st.app(f, vec![c]));
        let (ffa, ffc) = (st.app(f, vec![fa]), st.app(f, vec![fc]));
        let mut pos = |x, y| (st.atom(eq, vec![x, y]), true);
        let (ab, bc, other) = (pos(a, b), pos(b, c), pos(ffc, b));
        let (pa, pc) = ((st.atom(p, vec![ffa]), true), (st.atom(p, vec![ffc]), false));
        assert!(conflicts(&st, eq, &[ab, pa, pc]).is_empty());
        let mut found = conflicts(&st, eq, &[ab, pa, bc, pc, other]);
        assert_eq!(found.len(), 1);
        found[0].sort_unstable();
        let mut want = vec![ab, bc, pa, pc];
        want.sort_unstable();
        assert_eq!(found[0], want);
    }
}
