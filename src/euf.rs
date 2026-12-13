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
use std::collections::BTreeSet;
use std::collections::hash_map::Entry;
use std::time::Instant;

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

    /// Congruence to a fixpoint; the number of passes over the
    /// applications.
    fn close(&mut self) -> usize {
        let apps = std::mem::take(&mut self.apps);
        let mut passes = 0;
        loop {
            passes += 1;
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
        passes
    }
}

/// `work` gets the literals, the nodes and the applications visited by
/// the congruence closure.
fn refuted(st: &Store, eq: SymId, lits: &[Lit], opaque: bool, work: &mut usize) -> bool {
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
    let passes = if merged { c.close() } else { 0 };
    *work += lits.len() + c.parent.len() + passes * c.apps.len();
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
    tested(st, eq, lits, &mut 0)
}

/// As `inconsistent`; `work` gets the work of the test.
fn tested(st: &Store, eq: SymId, lits: &[Lit], work: &mut usize) -> bool {
    // rewriting inside the (often huge) epsilon terms is rarely needed
    refuted(st, eq, lits, true, work) || refuted(st, eq, lits, false, work)
}

/// Is the clause valid in logic with equality?
pub fn valid(st: &Store, eq: SymId, clause: &[Lit]) -> bool {
    let denied: Vec<Lit> = clause.iter().map(|&(a, s)| (a, !s)).collect();
    inconsistent(st, eq, &denied)
}

/// Why `lemmas` gives no lemmas.
#[derive(Debug, PartialEq, Eq)]
pub enum NoLemmas {
    /// The conclusion does not follow from the premises.
    NotImplied,
    /// The search for them ran out of `SPLIT_BUDGET`: they may exist,
    /// but the step must not be used.
    Stopped,
    /// The search for them reached the deadline: the same, and the search
    /// that needs them is out of time.
    Expired,
}

/// The valid clauses with which `conclusion` follows propositionally from
/// the clauses `premises`. Their search stops past `SPLIT_BUDGET` or at
/// `end`, the deadline of the search.
pub fn lemmas(
    st: &Store,
    eq: SymId,
    conclusion: &[Lit],
    mut premises: Vec<Vec<Lit>>,
    end: Option<Instant>,
) -> Result<Vec<Vec<Lit>>, NoLemmas> {
    premises.sort_by_key(Vec::len);
    let now: Vec<Lit> = conclusion.iter().map(|&(a, s)| (a, !s)).collect();
    let mut cores = Vec::new();
    let mut meter = Meter::new(SPLIT_BUDGET, end);
    let found = match meter.inconsistent(st, eq, &now) {
        Some(true) => conflict(st, eq, &now, &mut cores, &mut meter).map(|()| true),
        Some(false) => split(st, eq, &premises, now, &mut cores, &mut meter),
        None => None,
    };
    match found {
        Some(true) => {}
        Some(false) => return Err(NoLemmas::NotImplied),
        None if meter.work > meter.budget => return Err(NoLemmas::Stopped),
        None => return Err(NoLemmas::Expired),
    }
    Ok(cores
        .into_iter()
        .filter(|c| !c.iter().any(|&(a, s)| c.contains(&(a, !s))))
        .map(|c| c.into_iter().map(|(a, s)| (a, !s)).collect())
        .collect())
}

/// The most work of the search for the lemmas of one step: the literals
/// and the term nodes that each consistency test reads (those of `now`,
/// twice: epsilon terms opaque, then not), and at each literal the
/// premises it touches and the literals of the contradictions found so
/// far. The default strategies need at most 553 on the examples, and
/// 11 648 on five TPTP problems with equality. A refutation by
/// propagation through `n` premises needs about `n^2` times the size of
/// a literal. The budget takes 0.1 to 0.2 s, whatever the size of the
/// terms; the deadline of the search stops it too.
const SPLIT_BUDGET: usize = 4_000_000;

/// The work between two looks at the clock: about a millisecond, more
/// than any step of the default strategies needs on those problems.
const LOOK: usize = 16_384;

/// The work of a search for lemmas, and its stop: past a budget, or at
/// a deadline.
struct Meter {
    work: usize,
    budget: usize,
    end: Option<Instant>,
    /// The work at the next look at the clock.
    look: usize,
}

impl Meter {
    fn new(budget: usize, end: Option<Instant>) -> Self {
        Meter { work: 0, budget, end, look: LOOK }
    }

    /// `work` more; `None` past the budget (the work is then above it) or
    /// at the deadline.
    fn charge(&mut self, work: usize) -> Option<()> {
        self.work += work;
        if self.work > self.budget {
            return None;
        }
        if self.work >= self.look {
            self.look = self.work + LOOK;
            if self.end.is_some_and(|e| Instant::now() >= e) {
                return None;
            }
        }
        Some(())
    }

    /// `inconsistent`, charged with its work.
    fn inconsistent(&mut self, st: &Store, eq: SymId, lits: &[Lit]) -> Option<bool> {
        let mut work = 0;
        let found = tested(st, eq, lits, &mut work);
        self.charge(work)?;
        Some(found)
    }
}

/// Does every choice of a literal of each clause contradict `now`?
/// `cores` gets the contradictions; `None` if `meter` stops first.
///
/// As in unit propagation: a clause with a literal in `now` needs no
/// choice (that literal adds nothing to `now`); a literal whose complement
/// is in `now` is a contradiction that needs no lemma; and the first
/// clause left with at most one other literal goes first, without a
/// choice. Else the first clause left is a choice: each of its literals in
/// turn, `now` cut back to its length at the choice before the next one.
/// A refutation by unit propagation, as the many premises of global
/// subsumption, then makes no choice; the memory is linear in the clauses.
fn split(
    st: &Store,
    eq: SymId,
    clauses: &[Vec<Lit>],
    now: Vec<Lit>,
    cores: &mut Vec<Vec<Lit>>,
    meter: &mut Meter,
) -> Option<bool> {
    let mut p = Premises::new(clauses, now, meter);
    // the choices: a clause, the place of its next literal to try, and the
    // length of `now` before
    let mut choices: Vec<(u32, usize, usize)> = Vec::new();
    loop {
        let mut closed = false;
        while !closed && let Some(&c) = p.units.first() {
            match p.free_from(c, 0) {
                Some(i) => closed = p.add(st, eq, clauses[c as usize][i], cores)?,
                // its literals are all false
                None => closed = true,
            }
        }
        if !closed {
            let Some(&c) = p.open.first() else { return Some(false) };
            choices.push((c, 0, p.now.len()));
        }
        // the next literal of the last choice that leaves one
        loop {
            let Some(top) = choices.last_mut() else { return Some(true) };
            p.undo(top.2);
            let Some(i) = p.free_from(top.0, top.1) else {
                choices.pop();
                continue;
            };
            top.1 = i + 1;
            if !p.add(st, eq, clauses[top.0 as usize][i], cores)? {
                break;
            }
        }
    }
}

/// The clauses of `split` under the literals chosen, `now`, which `set`
/// holds: a clause with a literal in `set` is closed, else open; a literal
/// whose complement is in `set` is false.
struct Premises<'a> {
    clauses: &'a [Vec<Lit>],
    now: Vec<Lit>,
    /// By literal, the clauses it occurs in, once per occurrence.
    occurs: FxHashMap<Lit, Vec<u32>>,
    /// By clause, its literals in `set` and its literals false.
    counts: Vec<[usize; 2]>,
    /// The open clauses, and those of them with at most one literal not
    /// false, by their place.
    open: BTreeSet<u32>,
    units: BTreeSet<u32>,
    set: FxHashSet<Lit>,
    /// The work done, and the literals of the contradictions found.
    meter: &'a mut Meter,
    core_lits: usize,
}

impl<'a> Premises<'a> {
    fn new(clauses: &'a [Vec<Lit>], now: Vec<Lit>, meter: &'a mut Meter) -> Self {
        let mut occurs: FxHashMap<Lit, Vec<u32>> = FxHashMap::default();
        for (c, lits) in clauses.iter().enumerate() {
            for &l in lits {
                occurs.entry(l).or_default().push(c as u32);
            }
        }
        let mut p = Premises {
            clauses,
            now: Vec::new(),
            occurs,
            counts: vec![[0, 0]; clauses.len()],
            open: (0..clauses.len() as u32).collect(),
            units: BTreeSet::new(),
            set: FxHashSet::default(),
            meter,
            core_lits: 0,
        };
        for &l in &now {
            if p.set.insert(l) {
                p.count(l, true);
            }
        }
        p.now = now;
        for (c, lits) in clauses.iter().enumerate() {
            if p.counts[c][0] == 0 && lits.len() - p.counts[c][1] <= 1 {
                p.units.insert(c as u32);
            }
        }
        p
    }

    /// The counts of the clauses with literal `l` or its complement, as
    /// `l` joins `set` (`up`) or leaves it.
    fn count(&mut self, (a, s): Lit, up: bool) {
        for (l, k) in [((a, s), 0), ((a, !s), 1)] {
            let Some(cs) = self.occurs.get(&l) else { continue };
            self.meter.work += cs.len();
            for &c in cs {
                let n = &mut self.counts[c as usize];
                if up {
                    n[k] += 1;
                } else {
                    n[k] -= 1;
                }
                let [held, false_] = *n;
                if held == 0 {
                    self.open.insert(c);
                } else {
                    self.open.remove(&c);
                }
                if held == 0 && self.clauses[c as usize].len() - false_ <= 1 {
                    self.units.insert(c);
                } else {
                    self.units.remove(&c);
                }
            }
        }
    }

    /// The place of the first literal not false of clause `c` from place
    /// `from` on.
    fn free_from(&self, c: u32, from: usize) -> Option<usize> {
        let lits = &self.clauses[c as usize];
        (from..lits.len()).find(|&i| !self.set.contains(&(lits[i].0, !lits[i].1)))
    }

    /// `now` gets literal `l`, of an open clause and not false. Does it
    /// contradict then? A contradiction found before may show it; else a
    /// new one goes to `cores`. `None` if the meter stops.
    fn add(&mut self, st: &Store, eq: SymId, l: Lit, cores: &mut Vec<Vec<Lit>>) -> Option<bool> {
        self.now.push(l);
        self.set.insert(l);
        self.count(l, true);
        self.meter.charge(1 + self.core_lits)?;
        if cores.iter().any(|c| c.iter().all(|x| self.set.contains(x))) {
            return Some(true);
        }
        if !self.meter.inconsistent(st, eq, &self.now)? {
            return Some(false);
        }
        conflict(st, eq, &self.now, cores, self.meter)?;
        self.core_lits += cores.last().map_or(0, Vec::len);
        Some(true)
    }

    /// `now` back to its first `len` literals.
    fn undo(&mut self, len: usize) {
        while self.now.len() > len {
            let l = self.now.pop().unwrap();
            self.set.remove(&l);
            self.count(l, false);
        }
    }
}

/// A minimal contradiction among `now`, added to `cores`; `None` if
/// `meter` stops first.
fn conflict(st: &Store, eq: SymId, now: &[Lit], cores: &mut Vec<Vec<Lit>>, meter: &mut Meter) -> Option<()> {
    // a propositional one needs no lemma
    let set: FxHashSet<Lit> = now.iter().copied().collect();
    meter.charge(now.len())?;
    if let Some(&(a, s)) = now.iter().find(|&&(a, s)| set.contains(&(a, !s))) {
        cores.push(vec![(a, s), (a, !s)]);
        return Some(());
    }
    let mut core = now.to_vec();
    let mut i = 0;
    while i < core.len() {
        let l = core.remove(i);
        if !meter.inconsistent(st, eq, &core)? {
            core.insert(i, l);
            i += 1;
        }
    }
    cores.push(core);
    Some(())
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
    // without a budget or a deadline, it does not stop
    conflict(st, eq, lits, &mut cores, &mut Meter::new(usize::MAX, None))?;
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
#[derive(Default)]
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
                    // one hash of the signature, which may be long
                    match self.sigs.entry(sig) {
                        Entry::Occupied(v) if *v.get() != u => {
                            self.pending.push((u, *v.get(), Reason::Congruence))
                        }
                        Entry::Occupied(_) => {}
                        Entry::Vacant(v) => {
                            v.insert(u);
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

    /// Empty, its tables keeping their room.
    fn clear(&mut self) {
        self.index.clear();
        self.apps.clear();
        self.class.clear();
        self.members.clear();
        self.uses.clear();
        self.sigs.clear();
        self.why.clear();
        self.pending.clear();
    }
}

/// The search for contradictions among ground literals, made on the
/// model of every round of `fifo` and `cost`. Its tables stay from one
/// search to the next, emptied but not freed: made anew each time, they
/// grew from nothing every round, and the rehashing of the signatures
/// (long ones, of epsilon terms with many parameters) took much of it.
#[derive(Default)]
pub struct Conflicts {
    c: Explained,
    /// By predicate and classes of the arguments, the first literal.
    first: FxHashMap<(SymId, Vec<usize>), usize>,
}

impl Conflicts {
    /// Contradictions, in logic with equality, among the ground literals.
    pub fn find(&mut self, st: &Store, eq: SymId, lits: &[Lit]) -> Vec<Vec<Lit>> {
        let equation = |&(a, _): &Lit| st.atoms[a as usize].pred == eq;
        if !lits.iter().any(equation) {
            return Vec::new();
        }
        let (c, first) = (&mut self.c, &mut self.first);
        c.clear();
        first.clear();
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
        let ls = lemmas(&st, eq, &[(pb, true)], vec![vec![(ab, true), (pb, true)], vec![(pa, true)]], None);
        let ls = ls.unwrap();
        assert!(ls.len() == 1 && valid(&st, eq, &ls[0]));
        assert_eq!(lemmas(&st, eq, &[(pb, true)], vec![vec![(pa, true)]], None), Err(NoLemmas::NotImplied));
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
        let ls = lemmas(&st, eq, &[], premises, None).unwrap();
        assert!(ls.len() == 8 && ls.iter().all(|l| valid(&st, eq, l)));
    }

    /// `f(b) = c`, `~q(c)`, `~p`, then a chain of `n` atoms
    /// `r(g(..g(e_i)..))`, with `depth` times `g`, from `p` to `q(f(b))`:
    /// one lemma, at the end of a propagation through all.
    fn chain(st: &mut Store, eq: SymId, n: usize, depth: usize) -> Vec<Vec<Lit>> {
        let (f, g) = (st.sym("f", 1, false), st.sym("g", 1, false));
        let (q, r) = (st.sym("q", 1, true), st.sym("r", 1, true));
        let [b, c] = ["b", "c"].map(|n| {
            let s = st.sym(n, 0, false);
            st.app(s, vec![])
        });
        let fb = st.app(f, vec![b]);
        let ps = st.sym("p", 0, true);
        let mut prev = st.atom(ps, vec![]);
        let mut premises = vec![vec![(st.atom(eq, vec![fb, c]), true)], vec![(st.atom(q, vec![c]), false)]];
        premises.push(vec![(prev, false)]);
        for i in 0..n {
            let e = st.sym(&format!("e{i}"), 0, false);
            let mut t = st.app(e, vec![]);
            for _ in 0..depth {
                t = st.app(g, vec![t]);
            }
            let a = st.atom(r, vec![t]);
            premises.push(vec![(prev, i == 0), (a, true)]);
            prev = a;
        }
        premises.push(vec![(prev, false), (st.atom(q, vec![fb]), true)]);
        premises
    }

    /// The search for the lemmas stops past its budget, which counts the
    /// term nodes of the consistency tests: a chain of 4 000 atoms needs
    /// about 32 000 000 and one of 1 000 atoms with 20 `g` about
    /// 22 000 000; one of 100 atoms is within it.
    #[test]
    fn the_search_for_lemmas_stops() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let long = chain(&mut st, eq, 4000, 0);
        assert_eq!(lemmas(&st, eq, &[], long, None), Err(NoLemmas::Stopped));
        let deep = chain(&mut st, eq, 1000, 20);
        assert_eq!(lemmas(&st, eq, &[], deep, None), Err(NoLemmas::Stopped));
        let short = chain(&mut st, eq, 100, 0);
        let ls = lemmas(&st, eq, &[], short, None).unwrap();
        assert!(ls.len() == 1 && valid(&st, eq, &ls[0]));
    }

    /// The search for the lemmas stops at the deadline: a chain of 300
    /// atoms, within the budget, stops if the deadline is past.
    #[test]
    fn the_search_for_lemmas_stops_at_the_deadline() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let premises = chain(&mut st, eq, 300, 0);
        let past = Some(Instant::now());
        assert_eq!(lemmas(&st, eq, &[], premises.clone(), past), Err(NoLemmas::Expired));
        let ls = lemmas(&st, eq, &[], premises, None).unwrap();
        assert!(ls.len() == 1 && valid(&st, eq, &ls[0]));
    }

    /// The previous `split`, by recursion, with a copy of the clauses left
    /// at each level, in memory quadratic in the clauses.
    fn split_by_recursion(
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
                conflict(st, eq, now, cores, &mut Meter::new(usize::MAX, None)).unwrap();
                true
            } else {
                split_by_recursion(st, eq, &open, now, set, cores)
            };
            now.pop();
            set.remove(&(a, s));
            if !ok {
                return false;
            }
        }
        true
    }

    /// On random clauses over the equations and the atoms `p(t)` of the
    /// terms `a, b, c, f(a), f(b)`, and two propositional atoms, `split`
    /// finds the contradictions of the recursion, in the same order.
    #[test]
    fn split_agrees_with_the_recursion() {
        let mut st = Store::new();
        let eq = st.sym("=", 2, true);
        let (p, f) = (st.sym("p", 1, true), st.sym("f", 1, false));
        let mut terms: Vec<TermId> = ["a", "b", "c"]
            .iter()
            .map(|n| {
                let s = st.sym(n, 0, false);
                st.app(s, vec![])
            })
            .collect();
        terms.extend([terms[0], terms[1]].map(|t| st.app(f, vec![t])));
        let mut atoms = Vec::new();
        for (i, &t) in terms.iter().enumerate() {
            atoms.extend(terms[i + 1..].iter().map(|&u| st.atom(eq, vec![t, u])));
            atoms.push(st.atom(p, vec![t]));
        }
        for n in ["r", "s"] {
            let s = st.sym(n, 0, true);
            atoms.push(st.atom(s, vec![]));
        }
        let mut seed = 0x2545f4914f6cdd1du64;
        let mut next = move |m: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % m as u64) as usize
        };
        let draw = |next: &mut dyn FnMut(usize) -> usize, n: usize| -> Vec<Lit> {
            (0..n).map(|_| (atoms[next(atoms.len())], next(2) == 0)).collect()
        };
        let (mut closed, mut with_lemmas) = (0, 0);
        for _ in 0..5000 {
            let n = next(3);
            let now = draw(&mut next, n);
            let clauses: Vec<Vec<Lit>> = (0..1 + next(14))
                .map(|_| {
                    let n = 1 + next(3);
                    draw(&mut next, n)
                })
                .collect();
            if inconsistent(&st, eq, &now) {
                continue;
            }
            let (mut old_now, mut old_cores) = (now.clone(), Vec::new());
            let mut set = now.iter().copied().collect();
            let slices: Vec<&[Lit]> = clauses.iter().map(Vec::as_slice).collect();
            let old = split_by_recursion(&st, eq, &slices, &mut old_now, &mut set, &mut old_cores);
            let mut cores = Vec::new();
            let mut meter = Meter::new(usize::MAX, None);
            assert_eq!(split(&st, eq, &clauses, now, &mut cores, &mut meter), Some(old));
            assert_eq!(cores, old_cores);
            closed += old as usize;
            with_lemmas += cores.iter().any(|c| c.iter().all(|&(a, s)| !c.contains(&(a, !s)))) as usize;
        }
        assert!(closed > 1000 && with_lemmas > 1000, "{closed} {with_lemmas}");
    }

    /// One `Conflicts` serves several searches: the tables it keeps from
    /// one do not change the next.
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
        let mut search = Conflicts::default();
        assert!(search.find(&st, eq, &[ab, pa, pc]).is_empty());
        let mut want = vec![ab, bc, pa, pc];
        want.sort_unstable();
        for _ in 0..2 {
            let mut found = search.find(&st, eq, &[ab, pa, bc, pc, other]);
            assert_eq!(found.len(), 1);
            found[0].sort_unstable();
            assert_eq!(found[0], want);
            assert!(search.find(&st, eq, &[bc, other, pa, pc]).is_empty());
        }
    }
}
