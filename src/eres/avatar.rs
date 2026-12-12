//! Splitting (`avatar`), as Vampire's AVATAR (`Saturation/Splitter.cpp`):
//! a given clause that falls into parts without common variables,
//! `K1 | .. | Kk`, is split. Each part has a name, a variable of a second
//! SAT solver (a part met again, up to the names of its variables, has
//! the same name); the clause dies, and that solver gets the clause
//! `n1 | .. | nk`, with `~d` for each part `d` the clause depended on. The
//! model of the solver chooses the parts that hold: the clause of each part
//! chosen is given as an input clause, and depends on that part, as every
//! clause derived from it does. An empty clause that depends on the parts
//! `d1..dm` gives the solver `~d1 | .. | ~dm`, and the parts are chosen
//! again: the clauses that depend on a part no longer chosen are deleted.
//! When the solver finds its clauses unsatisfiable, the input is refuted.
//!
//! The names stand for formulas of the calculus: the name of part `K`
//! stands for `<K>`, the clause `K` at its own epsilon terms (those that
//! `make` gives to the clause of the part). Let `s` send each variable of
//! the split clause `C` to the closed value of its variable in the clause
//! of its part: the parts share no variable, so `C s` is
//! `<K1> | .. | <Kk>`, literal for literal, and the chain of `C` from its
//! own terms to `s` gives it from `<C>`. With the pairs of the clauses `C`
//! depends on, the main SAT problem implies the image of the clause of the
//! solver, the name `d` read as `<D>`; so it does for an empty clause, from
//! the chains of its premises at `bot`, as `refute` makes them. If the
//! clauses of the solver are unsatisfiable, so are their images: the
//! pairs of those that its refutation uses refute the input, and the main
//! solver finds and checks that refutation as any other. No name reaches
//! it.
//!
//! A clause simplifies another only if it is live and depends on no part
//! the other does not depend on (`usable`): no simplified clause is then
//! ever needed again when the parts change (Vampire freezes them instead).
//! Few parts are chosen: starting from none, each split clause whose
//! parts it depends on are chosen, and none of its own parts, gets one of
//! these true in the model (one chosen before, if one is), until nothing
//! changes. A ground literal is a part of its own; the parts `L` and `~L`
//! are the two signs of one variable. With `avsoft`, the solver looks
//! first for a model in which the parts chosen before still hold, as
//! iProver's soft assumptions: fewer clauses are deleted and given again.
//! When it cannot keep them all, the parts it blames make the class `core`
//! of the queues (a clause that depends on one of them), as iProver's
//! priority for the clauses of an unsatisfiable core.

use super::*;
use crate::refutation::{Solver, Terminate, failed, new_solver};

/// A part of split clauses.
struct Name {
    /// Its literal in the solver.
    lit: i32,
    /// Its clause: made, never given; copied when the part is chosen.
    part: u32,
    /// The closed values of the variables of `part`.
    closed: Box<[TermId]>,
    /// Is it chosen?
    chosen: bool,
    /// An empty clause that depends on it came since the last model.
    blamed: bool,
    /// With `soft`, it was among the names that the solver blamed the
    /// last time it could not keep them all (the class `core`).
    in_core: bool,
    /// The clauses that depend on it, since it was chosen.
    users: Vec<u32>,
    /// The splits of clauses that depend on it.
    assumed_by: Vec<u32>,
}

/// A split clause: the names it depended on, and those of its parts.
struct Split {
    deps: Box<[u32]>,
    parts: Box<[u32]>,
}

/// The names of the parts, and the SAT solver over them.
pub(super) struct Avatar {
    sat: Solver,
    /// The last variable of `sat`.
    nvars: i32,
    /// Each part (`part_key`), its name.
    by_part: FxHashMap<Box<[Lit]>, u32>,
    names: Vec<Name>,
    /// The variable of each ground atom that is a part.
    atoms: FxHashMap<AtomId, i32>,
    splits: Vec<Split>,
    /// The clauses of the solver, and per clause: the pairs that give its
    /// image, and the clauses whose own pairs (`dag_pairs`) that needs too.
    clauses: Vec<Box<[i32]>>,
    why: Vec<(Vec<Pair>, Vec<u32>)>,
    /// When the search ends.
    end: Option<Instant>,
    /// With `avsoft`, the parts chosen before are assumed, if they can be.
    soft: bool,
    /// The solver has clauses that the parts chosen may not satisfy.
    pub(super) dirty: bool,
}

impl Avatar {
    pub fn new(soft: bool) -> Self {
        Avatar {
            sat: new_solver(None),
            nvars: 0,
            by_part: FxHashMap::default(),
            names: Vec::new(),
            atoms: FxHashMap::default(),
            splits: Vec::new(),
            clauses: Vec::new(),
            why: Vec::new(),
            end: None,
            soft,
            dirty: false,
        }
    }

    /// The solver stops at `end`.
    pub fn deadline(&mut self, end: Option<Instant>) {
        self.sat.set_callbacks(Some(Terminate::new(end)));
        self.end = end;
    }

    fn lit(&self, k: u32) -> i32 {
        self.names[k as usize].lit
    }

    /// A clause of the solver, with the pairs and the clauses its image
    /// needs.
    fn add(&mut self, lits: Vec<i32>, pairs: Vec<Pair>, roots: Vec<u32>) {
        self.sat.add_clause(lits.iter().copied());
        self.clauses.push(lits.into_boxed_slice());
        self.why.push((pairs, roots));
        self.dirty = true;
    }

    /// Solve; with `soft`, first under the names chosen, but those of the
    /// empty clauses since the last call, and without them if they cannot
    /// all hold: then those that the solver blames are the new core. Were
    /// names assumed, and did that fail?
    fn solve(&mut self) -> (Option<bool>, bool, bool) {
        if !self.soft {
            return (self.sat.solve(), false, false);
        }
        let held = self.names.iter().filter(|x| x.chosen && !x.blamed).map(|x| x.lit);
        let assumed: Vec<i32> = held.collect();
        for x in &mut self.names {
            x.blamed = false;
        }
        if assumed.is_empty() {
            return (self.sat.solve(), false, false);
        }
        let r = self.sat.solve_with(assumed.iter().copied());
        if r != Some(false) {
            return (r, true, false);
        }
        let core: FxHashSet<i32> = assumed.into_iter().filter(|&l| self.sat.failed(l)).collect();
        for x in &mut self.names {
            x.in_core = core.contains(&x.lit);
        }
        (self.sat.solve(), true, true)
    }

    /// After a satisfiable call: the names to choose, as the module says.
    /// The names no longer chosen, and those newly chosen.
    fn choose(&mut self) -> (Vec<u32>, Vec<u32>) {
        let mut now = vec![false; self.names.len()];
        let mut missing: Vec<usize> = self.splits.iter().map(|s| s.deps.len()).collect();
        let mut todo: VecDeque<usize> = (0..self.splits.len()).filter(|&s| missing[s] == 0).collect();
        while let Some(s) = todo.pop_front() {
            let parts = &self.splits[s].parts;
            if parts.iter().any(|&k| now[k as usize]) {
                continue;
            }
            let holds = |k: &&u32| self.sat.value(self.lit(**k)) == Some(true);
            let before = parts.iter().filter(holds).find(|&&k| self.names[k as usize].chosen);
            let Some(&k) = before.or_else(|| parts.iter().find(holds)) else {
                debug_assert!(false, "the model satisfies the split clause");
                continue;
            };
            now[k as usize] = true;
            for &t in &self.names[k as usize].assumed_by {
                missing[t as usize] -= 1;
                if missing[t as usize] == 0 {
                    todo.push_back(t as usize);
                }
            }
        }
        let (mut leave, mut come) = (Vec::new(), Vec::new());
        for (k, x) in self.names.iter_mut().enumerate() {
            match (x.chosen, now[k]) {
                (true, false) => leave.push(k as u32),
                (false, true) => come.push(k as u32),
                _ => {}
            }
            x.chosen = now[k];
        }
        (leave, come)
    }

    /// Once the clauses of the solver are unsatisfiable: the pairs that
    /// refute the input with the pairs of the clauses returned. Only those
    /// of the clauses that a refutation uses: a fresh solver has each
    /// clause with a guard, assumed, and those it blames are kept (all of
    /// them, should it stop at the deadline). Also how many.
    fn refutation(&self) -> (Vec<Pair>, Vec<u32>, usize) {
        let mut sat = new_solver(self.end);
        let guard = |i: usize| self.nvars + 1 + i as i32;
        for (i, c) in self.clauses.iter().enumerate() {
            sat.add_clause(c.iter().copied().chain([-guard(i)]));
        }
        let all: Vec<i32> = (0..self.clauses.len()).map(guard).collect();
        let used = failed(&mut sat, &all).unwrap_or(all);
        let (mut pairs, mut roots) = (Vec::new(), Vec::new());
        for &g in &used {
            let (p, r) = &self.why[(g - self.nvars - 1) as usize];
            pairs.extend_from_slice(p);
            roots.extend_from_slice(r);
        }
        (pairs, roots, used.len())
    }
}

impl Eres {
    /// With `avsoft`: do the parts `deps` include one of the last core?
    pub(super) fn in_core(&self, deps: &[u32]) -> bool {
        let Some(a) = &self.avatar else { return false };
        deps.iter().any(|&d| a.names[d as usize].in_core)
    }

    /// With `avatar`: the parts that the premises `pv` depend on, sorted.
    pub(super) fn deps_of(&self, pv: &[Premise]) -> Box<[u32]> {
        if self.avatar.is_none() {
            return Box::new([]);
        }
        let mut deps: Vec<u32> =
            pv.iter().flat_map(|p| self.clauses[p.0 as usize].deps.iter().copied()).collect();
        deps.sort_unstable();
        deps.dedup();
        deps.into_boxed_slice()
    }

    /// Clause `id` depends on the parts `deps`: it goes when one of them is
    /// no longer chosen. Nothing without `avatar`.
    pub(super) fn depend(&mut self, id: u32, deps: Box<[u32]>) {
        let Some(a) = &mut self.avatar else { return };
        for &d in deps.iter() {
            a.names[d as usize].users.push(id);
        }
        self.clauses[id as usize].deps = deps;
    }

    /// The empty clause from the premises `pv` at their values, which
    /// depend on the parts `deps`: a refutation if there are none; else
    /// the solver of `avatar` learns that those parts do not all hold.
    pub(super) fn empty(&mut self, st: &mut Store, pv: Vec<Premise>, deps: &[u32]) {
        if deps.is_empty() {
            self.refute(st, pv);
            return;
        }
        let pairs = self.bot_pairs(st, &pv);
        let roots = pv.iter().map(|p| p.0).collect();
        let a = self.avatar.as_mut().expect("only clauses of avatar depend on parts");
        let lits = deps.iter().map(|&d| -a.lit(d)).collect();
        a.add(lits, pairs, roots);
        for &d in deps {
            a.names[d as usize].blamed = true;
        }
        self.stats.conflicts += 1;
    }

    /// With `avatar`, clause `g`, given and not subsumed: split it if it
    /// has several parts, or if it depends on parts and is a part with a
    /// name already, but not one it depends on (Vampire's `known`
    /// components). The solver learns that one of its parts holds if those
    /// it depends on do, and it dies. Never the clause of a part: split
    /// again, it would give the clause `~n | n` and nothing else. Did it
    /// split?
    pub(super) fn split_given(&mut self, st: &mut Store, g: u32) -> bool {
        let x = &self.clauses[g as usize];
        if matches!(x.origin, Origin::Component) || x.definition {
            return false;
        }
        let (lits, deps) = (x.lits.clone(), x.deps.clone());
        let parts = parts(st, &lits);
        if parts.len() < 2 && deps.is_empty() {
            return false;
        }
        let keys: Vec<(Box<[Lit]>, Vec<u32>)> = parts.iter().map(|p| part_key(st, &lits, p)).collect();
        let Some(a) = &self.avatar else { return false };
        if parts.len() < 2 && !a.by_part.get(&keys[0].0).is_some_and(|k| !deps.contains(k)) {
            return false;
        }
        let t0 = Instant::now();
        self.make(st, g);
        self.stats.us_make += t0.elapsed().as_micros() as u64;
        let x = &self.clauses[g as usize];
        let (own, ids, goal, level, depth) = (x.own.clone(), x.ids.clone(), x.goal, x.level, x.depth);
        // each variable of `g` at the closed value of its variable in the
        // clause of its part
        let mut vals: FxHashMap<u32, TermId> = FxHashMap::default();
        let mut names = Vec::with_capacity(keys.len());
        for (key, order) in keys {
            let k = self.name(st, key, order.len() as u32, goal, level, depth);
            let closed = &self.avatar.as_ref().unwrap().names[k as usize].closed;
            for (j, &v) in order.iter().enumerate() {
                vals.insert(ids[v as usize], closed[j]);
            }
            names.push(k);
        }
        let pairs = chain(st, &own, &vals);
        let a = self.avatar.as_mut().unwrap();
        let clause = deps.iter().map(|&d| -a.lit(d)).chain(names.iter().map(|&k| a.lit(k))).collect();
        a.add(clause, pairs, vec![g]);
        let s = a.splits.len() as u32;
        for &d in deps.iter() {
            a.names[d as usize].assumed_by.push(s);
        }
        a.splits.push(Split { deps, parts: names.into_boxed_slice() });
        self.kill(g);
        self.stats.splits += 1;
        self.stats.avatar_parts += parts.len();
        true
    }

    /// The name of part `key` (over the variables `0..n`), new if need be:
    /// then its clause is made at once, but never given; its marks are
    /// those of the clause split (`goal`, `level`, `depth`), and it
    /// descends from the goal if one of the clauses split does.
    fn name(&mut self, st: &mut Store, key: Box<[Lit]>, n: u32, goal: bool, level: u32, depth: u32) -> u32 {
        let a = self.avatar.as_mut().unwrap();
        if let Some(&k) = a.by_part.get(&key) {
            let p = a.names[k as usize].part;
            self.clauses[p as usize].goal |= goal;
            return k;
        }
        let k = a.names.len() as u32;
        let lit = match key[..] {
            [(atom, sign)] if n == 0 => {
                let next = a.nvars + 1;
                let v = *a.atoms.entry(atom).or_insert(next);
                a.nvars = a.nvars.max(v);
                if sign { v } else { -v }
            }
            _ => {
                a.nvars += 1;
                a.nvars
            }
        };
        a.by_part.insert(key.clone(), k);
        let p = self.push(st, key.into_vec(), n, Origin::Component, Box::new([]), Box::new([]), None);
        self.make(st, p);
        let x = &mut self.clauses[p as usize];
        (x.dead, x.active, x.goal, x.level, x.depth) = (true, true, goal, level, depth);
        let closed = closed_values(st, &x.own).into_boxed_slice();
        let name = Name {
            lit,
            part: p,
            closed,
            chosen: false,
            blamed: false,
            in_core: false,
            users: Vec::new(),
            assumed_by: Vec::new(),
        };
        self.avatar.as_mut().unwrap().names.push(name);
        k
    }

    /// With `avatar`, once the solver has new clauses (no inference is
    /// left to make): if they are unsatisfiable, the refutation; else the
    /// parts are chosen again, the clauses that depend on a part no longer
    /// chosen are deleted, and the clauses of the parts newly chosen are
    /// given first. `Some(Running)` if the solver stopped at the deadline;
    /// if the search for the equality lemmas of a step of the refutation
    /// stopped, there is no refutation, and as the parts can no longer be
    /// chosen, the search can go no further.
    pub(super) fn choose_parts(&mut self, st: &mut Store) -> Option<Status> {
        let a = self.avatar.as_mut()?;
        self.stats.models += 1;
        let (r, soft, failed) = a.solve();
        self.stats.soft += soft as usize;
        self.stats.soft_failed += failed as usize;
        if r.is_some() {
            a.dirty = false;
        }
        let (leave, come) = match r {
            None => return Some(Status::Running),
            Some(false) => {
                let (mut pairs, roots, used) = a.refutation();
                self.stats.split_core = used;
                let mut lemmas = Vec::new();
                let dag = match self.dag_pairs(st, &roots, &mut lemmas) {
                    Ok(dag) => dag,
                    Err(stop) => {
                        self.lemmas_stopped(stop);
                        return Some(self.no_further());
                    }
                };
                pairs.extend(dag);
                self.stats.proof_pairs = pairs.len();
                self.refuted = Some((pairs, lemmas));
                return None;
            }
            Some(true) => a.choose(),
        };
        for &k in &leave {
            for c in std::mem::take(&mut a.names[k as usize].users) {
                let x = &mut self.clauses[c as usize];
                if !x.dead {
                    (x.dead, x.active) = (true, true);
                    self.stats.retracted += 1;
                }
            }
        }
        for k in come {
            self.assert_part(st, k);
        }
        None
    }

    /// Part `k` is chosen: a copy of its clause, which depends on it, is
    /// given before the waiting clauses.
    fn assert_part(&mut self, st: &Store, k: u32) {
        let p = self.avatar.as_ref().unwrap().names[k as usize].part;
        let x = &self.clauses[p as usize];
        let (lits, n, own, ids) = (x.lits.to_vec(), x.nvars, x.own.clone(), x.ids.clone());
        let (goal, level, depth) = (x.goal, x.level, x.depth);
        let id = self.push(st, lits, n, Origin::Component, own, ids, Some(Box::new([])));
        let c = &mut self.clauses[id as usize];
        (c.goal, c.level, c.depth) = (goal, level, depth);
        self.depend(id, Box::new([k]));
        self.inputs_left.push_back(id);
    }
}

/// The parts of clause `lits`: its literals (by their places) grouped so
/// that literals with a common variable are in one part, the parts in the
/// order of their first literals. A ground literal is a part of its own.
fn parts(st: &Store, lits: &[Lit]) -> Vec<Vec<usize>> {
    fn find(root: &mut [usize], mut i: usize) -> usize {
        while root[i] != i {
            root[i] = root[root[i]];
            i = root[i];
        }
        i
    }
    let mut root: Vec<usize> = (0..lits.len()).collect();
    let mut first: FxHashMap<u32, usize> = FxHashMap::default();
    let mut vars = Vec::new();
    for (i, &(a, _)) in lits.iter().enumerate() {
        vars.clear();
        for &t in st.atoms[a as usize].args.iter() {
            vars_of(st, t, &mut vars);
        }
        for &v in &vars {
            let j = *first.entry(v).or_insert(i);
            let (ri, rj) = (find(&mut root, i), find(&mut root, j));
            root[ri.max(rj)] = ri.min(rj);
        }
    }
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut at: FxHashMap<usize, usize> = FxHashMap::default();
    for i in 0..lits.len() {
        let r = find(&mut root, i);
        let k = *at.entry(r).or_insert_with(|| {
            out.push(Vec::new());
            out.len() - 1
        });
        out[k].push(i);
    }
    out
}

/// Part `part` of clause `lits` as a clause of its own: its literals in a
/// stable order by predicate, sign and weight, its variables numbered
/// `0..` in order of occurrence; and the variable of `lits` that each of
/// those is. Variants whose literals come in the same order so are the
/// same.
fn part_key(st: &mut Store, lits: &[Lit], part: &[usize]) -> (Box<[Lit]>, Vec<u32>) {
    let mut sorted: Vec<Lit> = part.iter().map(|&i| lits[i]).collect();
    sorted.sort_by_key(|&(a, s)| (st.atoms[a as usize].pred, s, lit_weight(st, a)));
    let (key, order) = numbered(st, &sorted);
    (key.into_boxed_slice(), order)
}
