//! Inst-Gen on the clauses of function-free problems (EPR), for the `epr`
//! strategy.
//!
//! The model-guided search (`search`) is Inst-Gen over epsilon terms: an
//! instance of an input clause is a chain of critical formulas, one per
//! variable, each over a new atom with nested epsilon terms. When the
//! clauses have no function symbols, this module runs Inst-Gen on the
//! clauses themselves (Ganzinger and Korovin): an instance is the input
//! clause under a substitution, which may leave variables, and its SAT
//! clause is its grounding with one constant `bot`, over the atoms of the
//! problem. Only the instances of the final unsatisfiable core become
//! chains of critical formulas (`Search::add_chain`), in the main solver
//! and in the proof.
//!
//! Each round solves; every instance selects a literal that is true in the
//! model (the one it had, while it stays true); a selected literal that
//! unifies with a selected literal of opposite sign is a conflict, and the
//! two clauses under the unifier are new instances. The instances wait in a
//! queue, oldest first, without duplicates. When none is waiting and no
//! conflict asks for a new one, the clauses are satisfiable. (If the queue
//! overflowed, every selected literal is looked at again first.) The
//! fingerprints sample the argument positions where the input clauses
//! have constants most often, as `index::fingerprint` only looks at the
//! first three.

use crate::index::{fingerprint_flat, Index, LEN};
use crate::resolution::InputClause;
use crate::rawsat::RawSat;
use crate::store::{AtomId, Store, SymId, TermId};
use crate::unify::Unifier;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::time::Instant;

const NONE: u32 = u32::MAX;
/// Instances waiting, at most (more are dropped, and looked for again).
const MAX_PENDING: usize = 1_000_000;

pub enum GStatus {
    Running,
    Refuted,
    /// No conflict gives a new instance: the clauses are satisfiable.
    Satisfiable,
}

#[derive(Default, Debug)]
pub struct GroundStats {
    pub rounds: usize,
    pub instances: usize,
    pub atoms: usize,
    pub conflicts: usize,
    /// Instances dropped because the queue was full.
    pub dropped: usize,
    pub unified: usize,
    pub sat_ms: u128,
    pub scan_ms: u128,
}

/// An instance: input clause `clause` under `sigma` (its variables to
/// terms over `0..nvars`), its literals, and its SAT clause.
struct Inst {
    clause: u32,
    sigma: Box<[TermId]>,
    nvars: u32,
    lits: Box<[(AtomId, bool)]>,
    sat: Box<[i32]>,
}

pub struct Ground {
    clauses: Vec<InputClause>,
    bot: TermId,
    sat: RawSat,
    /// SAT variable `v` is ground atom `atoms[v - 1]`.
    atoms: Vec<AtomId>,
    var_of: FxHashMap<AtomId, i32>,
    insts: Vec<Inst>,
    keys: FxHashSet<(u32, Box<[TermId]>)>,
    /// The literals of all instances, by predicate and sign (slots into
    /// `slots`: instance and literal).
    index: FxHashMap<(SymId, bool), Index>,
    /// Per predicate, the argument positions its fingerprints sample: those
    /// where the input clauses have constants most often.
    positions: FxHashMap<SymId, Box<[u32]>>,
    slots: Vec<(u32, u32)>,
    /// The selected literal of each instance.
    sel: Vec<u32>,
    /// Instances that conflicts ask for, not made yet, oldest first (their
    /// keys are in `keys` already). If some were dropped because the queue
    /// was full, every selected literal is looked at again before the
    /// clauses can be called satisfiable.
    pending: VecDeque<(u32, Box<[TermId]>, u32)>,
    overflow: bool,
    rescan: bool,
    u: Unifier,
    cand: Vec<u32>,
    model: Vec<bool>,
    deadline: Option<Instant>,
    pub stats: GroundStats,
}

impl Ground {
    /// `None` unless every argument of every atom is a variable or ground.
    pub fn new(st: &mut Store, clauses: Vec<InputClause>, bot: TermId, deadline: Option<Instant>) -> Option<Ground> {
        if !flat(st, &clauses) {
            return None;
        }
        let mut sat = RawSat::new(deadline);
        // near-minimal models: atoms false unless forced, so clauses mostly
        // select negative literals and conflicts stay near the goal (on
        // the 100 EPU problems of CASC-30, 30 s: 29 proofs, against 18
        // with CaDiCaL's default, true)
        sat.set_option("phase", 0);
        let mut g = Ground {
            positions: positions(st, &clauses),
            clauses,
            bot,
            sat,
            atoms: Vec::new(),
            var_of: FxHashMap::default(),
            insts: Vec::new(),
            keys: FxHashSet::default(),
            index: FxHashMap::default(),
            slots: Vec::new(),
            sel: Vec::new(),
            pending: VecDeque::new(),
            overflow: false,
            rescan: false,
            u: Unifier::default(),
            cand: Vec::new(),
            model: Vec::new(),
            deadline,
            stats: GroundStats::default(),
        };
        for c in 0..g.clauses.len() {
            let n = g.clauses[c].nvars;
            let sigma: Box<[TermId]> = (0..n).map(|v| st.var(v)).collect();
            if g.keys.insert((c as u32, sigma.clone())) {
                g.add_instance(st, c as u32, sigma, n);
            }
        }
        Some(g)
    }

    fn var(&mut self, a: AtomId) -> i32 {
        if let Some(&v) = self.var_of.get(&a) {
            return v;
        }
        self.atoms.push(a);
        let v = self.atoms.len() as i32;
        self.var_of.insert(a, v);
        v
    }

    fn fingerprint(&self, st: &Store, a: AtomId) -> crate::index::Fingerprint {
        let at = &st.atoms[a as usize];
        fingerprint_flat(st, &at.args, &self.positions[&at.pred])
    }

    /// Queue input clause `c` under `sigma` (its variables numbered in
    /// order of first occurrence), unless it is made or queued already.
    fn propose(&mut self, c: u32, sigma: Box<[TermId]>, nvars: u32) {
        if self.keys.contains(&(c, sigma.clone())) {
            return;
        }
        if self.pending.len() >= MAX_PENDING {
            self.overflow = true;
            self.stats.dropped += 1;
            return;
        }
        self.keys.insert((c, sigma.clone()));
        self.pending.push_back((c, sigma, nvars));
    }

    /// Make input clause `c` under `sigma` an instance (its key is in `keys`).
    fn add_instance(&mut self, st: &mut Store, c: u32, sigma: Box<[TermId]>, nvars: u32) {
        let i = self.insts.len() as u32;
        let env = |v: u32| sigma.get(v as usize).copied();
        let mut memo = FxHashMap::default();
        let src = self.clauses[c as usize].lits.clone();
        let lits: Box<[(AtomId, bool)]> = src.iter().map(|&(a, s)| (st.subst_atom(a, &env, &mut memo), s)).collect();
        let bot = self.bot;
        let genv = |_: u32| Some(bot);
        let mut gmemo = FxHashMap::default();
        let mut sat = Vec::with_capacity(lits.len());
        for (k, &(a, s)) in lits.iter().enumerate() {
            let ga = st.subst_atom(a, &genv, &mut gmemo);
            let v = self.var(ga);
            sat.push(if s { v } else { -v });
            let pred = st.atoms[a as usize].pred;
            let fp = self.fingerprint(st, a);
            self.index.entry((pred, s)).or_insert_with(Index::new).insert(&fp, self.slots.len() as u32);
            self.slots.push((i, k as u32));
        }
        self.sat.add_clause(&sat);
        self.insts.push(Inst { clause: c, sigma, nvars, lits, sat: sat.into_boxed_slice() });
        self.sel.push(NONE);
        self.stats.instances += 1;
        self.stats.atoms = self.atoms.len();
    }

    fn true_lit(&self, l: i32) -> bool {
        let v = self.model[l.unsigned_abs() as usize - 1];
        if l > 0 {
            v
        } else {
            !v
        }
    }

    /// One round: solve, select, queue the new conflicts, and make
    /// instances from the oldest ones, at most `batch` new ones.
    pub fn round(&mut self, st: &mut Store, batch: usize) -> GStatus {
        self.stats.rounds += 1;
        let t0 = Instant::now();
        let r = self.sat.solve();
        self.stats.sat_ms += t0.elapsed().as_millis();
        match r {
            Some(false) => return GStatus::Refuted,
            None => return GStatus::Running,
            Some(true) => {}
        }
        self.model = (1..=self.atoms.len() as i32).map(|v| self.sat.value(v)).collect();
        let t1 = Instant::now();
        // selection: keep a literal that is still true
        let mut fresh = Vec::new();
        let rescan = std::mem::take(&mut self.rescan);
        for i in 0..self.insts.len() {
            let s = self.sel[i];
            if s != NONE && self.true_lit(self.insts[i].sat[s as usize]) {
                if rescan {
                    fresh.push(i as u32);
                }
                continue;
            }
            let k = self.insts[i].sat.iter().position(|&l| self.true_lit(l)).expect("a satisfied clause") as u32;
            self.sel[i] = k;
            fresh.push(i as u32);
        }
        // conflicts of newly selected literals with selected ones
        for &i in &fresh {
            let k = self.sel[i as usize];
            let (a, s) = self.insts[i as usize].lits[k as usize];
            let pred = st.atoms[a as usize].pred;
            let Some(idx) = self.index.get(&(pred, !s)) else { continue };
            self.cand.clear();
            idx.unifiable(&self.fingerprint(st, a), &mut self.cand);
            let cands = std::mem::take(&mut self.cand);
            for &slot in &cands {
                let (j, l) = self.slots[slot as usize];
                if j != i && self.sel[j as usize] == l {
                    self.stats.conflicts += 1;
                    self.conflict(st, i, k, j, l);
                }
            }
            self.cand = cands;
            if self.deadline.map_or(false, |d| Instant::now() >= d) {
                return GStatus::Running;
            }
        }
        // the oldest instances asked for
        let mut added = 0;
        while added < batch {
            let Some((c, sigma, n)) = self.pending.pop_front() else { break };
            self.add_instance(st, c, sigma, n);
            added += 1;
        }
        self.stats.scan_ms += t1.elapsed().as_millis();
        if std::env::var_os("EPIC_GROUND_DEBUG").is_some() {
            eprintln!(
                "% inst-gen round {}: fresh {} added {} pending {} (instances {} atoms {})",
                self.stats.rounds,
                fresh.len(),
                added,
                self.pending.len(),
                self.stats.instances,
                self.stats.atoms
            );
        }
        if added == 0 && self.pending.is_empty() && self.overflow {
            self.overflow = false;
            self.rescan = true;
            return GStatus::Running;
        }
        if added == 0 && self.pending.is_empty() {
            if std::env::var_os("EPIC_GROUND_CHECK").is_some() {
                self.check_saturated(st);
            }
            GStatus::Satisfiable
        } else {
            GStatus::Running
        }
    }

    /// Queue the two instances that the conflict of literal `k` of `i` and
    /// `l` of `j` asks for, if they unify.
    fn conflict(&mut self, st: &mut Store, i: u32, k: u32, j: u32, l: u32) {
        let (ni, nj) = (self.insts[i as usize].nvars as usize, self.insts[j as usize].nvars as usize);
        self.u.reset(ni, nj);
        let a = self.insts[i as usize].lits[k as usize].0;
        let b = self.insts[j as usize].lits[l as usize].0;
        let (x, y) = (st.atoms[a as usize].args.clone(), st.atoms[b as usize].args.clone());
        if !x.iter().zip(y.iter()).all(|(&x, &y)| self.u.unify(st, x, 0, y, 1)) {
            return;
        }
        self.stats.unified += 1;
        for (m, bank) in [(i, 0u8), (j, 1u8)] {
            let mut names = FxHashMap::default();
            let sigma: Box<[TermId]> =
                self.insts[m as usize].sigma.clone().iter().map(|&t| self.u.resolve(st, t, bank, &mut names)).collect();
            let c = self.insts[m as usize].clause;
            self.propose(c, sigma, names.len() as u32);
        }
    }

    /// Debugging: every pair of selected literals of opposite sign that
    /// unify, without the index, and what their instances would be.
    fn check_saturated(&mut self, st: &mut Store) {
        let n = self.insts.len();
        let (mut pairs, mut missed, mut indexed) = (0, 0, 0);
        for i in 0..n {
            let (a, s) = self.insts[i].lits[self.sel[i] as usize];
            if !s {
                continue;
            }
            for j in 0..n {
                let (b, t) = self.insts[j].lits[self.sel[j] as usize];
                if t || st.atoms[a as usize].pred != st.atoms[b as usize].pred {
                    continue;
                }
                self.u.reset(self.insts[i].nvars as usize, self.insts[j].nvars as usize);
                let (x, y) = (st.atoms[a as usize].args.clone(), st.atoms[b as usize].args.clone());
                if !x.iter().zip(y.iter()).all(|(&x, &y)| self.u.unify(st, x, 0, y, 1)) {
                    continue;
                }
                pairs += 1;
                for (m, bank) in [(i, 0u8), (j, 1u8)] {
                    let mut names = FxHashMap::default();
                    let sigma: Box<[TermId]> = self.insts[m].sigma.clone().iter().map(|&t| self.u.resolve(st, t, bank, &mut names)).collect();
                    if !self.keys.contains(&(self.insts[m].clause, sigma)) {
                        missed += 1;
                        if missed <= 3 {
                            eprintln!("% missed: {} with {}", st.show_atom(a), st.show_atom(b));
                        }
                    }
                }
                let pred = st.atoms[a as usize].pred;
                self.cand.clear();
                if let Some(idx) = self.index.get(&(pred, false)) {
                    idx.unifiable(&fingerprint_flat(st, &x, &self.positions[&pred]), &mut self.cand);
                }
                if self.cand.iter().any(|&sl| self.slots[sl as usize] == (j as u32, self.sel[j])) {
                    indexed += 1;
                }
            }
        }
        eprintln!("% saturation check: {} unifiable selected pairs, {} found by the index, {} new instances; {:?}", pairs, indexed, missed, self.stats);
    }

    /// The instances of an unsatisfiable core, as (clause, ground
    /// substitution): their variables at `bot`.
    pub fn core(&mut self, st: &mut Store) -> Vec<(u32, Box<[TermId]>)> {
        let mut sat = RawSat::new(self.deadline);
        let base = self.atoms.len() as i32;
        let mut sels = Vec::with_capacity(self.insts.len());
        for (k, inst) in self.insts.iter().enumerate() {
            let sel = base + 1 + k as i32;
            let mut clause = inst.sat.to_vec();
            clause.push(-sel);
            sat.add_clause(&clause);
            sels.push(sel);
        }
        let used: Vec<usize> = if sat.solve_with(&sels) == Some(false) {
            (0..self.insts.len()).filter(|&k| sat.failed(sels[k])).collect()
        } else {
            (0..self.insts.len()).collect()
        };
        let bot = self.bot;
        let genv = |_: u32| Some(bot);
        used.into_iter()
            .map(|k| {
                let inst = &self.insts[k];
                let mut memo = FxHashMap::default();
                let sigma: Box<[TermId]> = inst.sigma.iter().map(|&t| st.subst_term(t, &genv, &mut memo)).collect();
                (inst.clause, sigma)
            })
            .collect()
    }

    pub fn clause(&self, c: u32) -> &InputClause {
        &self.clauses[c as usize]
    }
}

/// Is every argument of every atom a variable or ground? (Then the
/// clauses are in EPR, or near it: ground terms act as constants.)
pub fn flat(st: &Store, clauses: &[InputClause]) -> bool {
    clauses.iter().all(|c| {
        c.lits.iter().all(|&(a, _)| st.atoms[a as usize].args.iter().all(|&t| st.is_var(t).is_some() || st.is_ground(t)))
    })
}

/// For each predicate, its argument positions by how many input literals
/// have a constant there, most first (the first `LEN` are sampled).
fn positions(st: &Store, clauses: &[InputClause]) -> FxHashMap<SymId, Box<[u32]>> {
    let mut count: FxHashMap<SymId, Vec<u32>> = FxHashMap::default();
    for c in clauses {
        for &(a, _) in &c.lits {
            let at = &st.atoms[a as usize];
            let n = count.entry(at.pred).or_default();
            if n.len() < at.args.len() {
                n.resize(at.args.len(), 0);
            }
            for (k, &t) in at.args.iter().enumerate() {
                if st.is_var(t).is_none() {
                    n[k] += 1;
                }
            }
        }
    }
    count
        .into_iter()
        .map(|(p, n)| {
            let mut pos: Vec<u32> = (0..n.len() as u32).collect();
            pos.sort_by_key(|&k| std::cmp::Reverse(n[k as usize]));
            pos.truncate(LEN);
            (p, pos.into_boxed_slice())
        })
        .collect()
}
