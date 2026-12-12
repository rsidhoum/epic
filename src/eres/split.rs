//! Splitting of input clauses before the search (`split`), as iProver's
//! ground splitting: an input clause `G | K1 | .. | Kn`, whose ground
//! literals are `G` and whose other literals fall into parts `Ki` that
//! share no variable, is replaced by the ground clause `G | n1 | .. | nn`
//! and the clauses `~ni | Ki`, where each `ni` is a new atom without
//! arguments, `$defN`. The ground clause is then a propositional choice
//! between the parts, and each part is searched on its own. A clause is
//! split when it has two parts or more, or one part and two ground
//! literals or more, as iProver does. The clauses that `pe` and `prep`
//! made from the input clauses are split too: they are made first (their
//! own epsilon terms, their justification), as when they are given.
//!
//! Justification. Let `ei` be the own epsilon terms of `Ki` alone (its
//! variables numbered `0..`, outer first, as `make` takes them) and `vi`
//! their closed values. The name `ni` stands for `Ki` at `vi`, a closed
//! formula, in `defs`, which `make` expands as it expands the names of
//! the clausal form: names never reach the critical formulas. The ground
//! clause is the clause split at the values `vi` of its variables: it is
//! derived from it, and `make` finds the critical formulas that take the
//! clause there. The clause `~ni | Ki` stands at `ei`, where it is
//! `~Ki(vi) | Ki(vi)`, a tautology: it needs no pair. At other values `t`,
//! the chain from `ei` to `t` gives `Ki(vi) -> Ki(t)`, which is what the
//! clause says there.
//!
//! Equal parts (the same literals once their variables are numbered) get
//! the same name, and one clause `~ni | Ki`: their terms are the same. A
//! part may hold the names of `nmN`: its terms are those of the part with
//! them expanded. Not with native equality (rewriting would join the parts
//! again) nor in higher-order problems.

use super::*;
use crate::store::FId;

/// The name of a part, and the closed values of its own epsilon terms.
type Named = (AtomId, Vec<TermId>);

/// The marks that the clauses made by a split take from the clause split:
/// whether it descends from the goal, its level, its depth.
type Marks = (bool, u32, u32);

impl Eres {
    /// With `split`, before the first pick: split the input clauses left
    /// (and those that `pe` and `prep` made), the new clauses in the place
    /// of the clause split among them, which is dead.
    pub(super) fn split_inputs(&mut self, st: &mut Store) {
        if self.eq.is_some() || self.beta.is_some() || self.abstraction.is_some() || self.refuted.is_some() {
            return;
        }
        let t0 = Instant::now();
        let mut names: FxHashMap<FId, Named> = FxHashMap::default();
        let mut left = VecDeque::with_capacity(self.inputs_left.len());
        for c in std::mem::take(&mut self.inputs_left) {
            let live = !self.clauses[c as usize].dead;
            match live.then(|| self.split(st, c, &mut names)).flatten() {
                Some(new) => left.extend(new),
                None => left.push_back(c),
            }
        }
        self.inputs_left = left;
        self.stats.us_prune += t0.elapsed().as_micros() as u64;
    }

    /// Split clause `c`, if it has two parts or more, or one and two ground
    /// literals or more: the new clauses, the ground one first.
    fn split(&mut self, st: &mut Store, c: u32, names: &mut FxHashMap<FId, Named>) -> Option<Vec<u32>> {
        let (mut main, parts) = parts(st, &self.clauses[c as usize].lits);
        if parts.len() < 2 && (parts.is_empty() || main.len() < 2) {
            return None;
        }
        // the ground clause is derived from `c`, which needs its own terms
        // (`pe` and `prep` make clauses that do not have them yet)
        self.make(st, c);
        let x = &self.clauses[c as usize];
        let marks = (x.goal, x.level, x.depth);
        let mut values = vec![self.bot; x.nvars as usize];
        let mut new = Vec::new();
        for part in parts {
            let (part, order) = numbered(st, &part);
            let form = clause_form(st, &part);
            let (name, vals) = match names.get(&form) {
                Some(named) => named.clone(),
                None => {
                    let named = self.name_part(st, part, order.len() as u32, form, marks, &mut new);
                    names.insert(form, named.clone());
                    named
                }
            };
            for (&v, &t) in order.iter().zip(&vals) {
                values[v as usize] = t;
            }
            main.push((name, true));
        }
        // two equal parts have one name; a tautology is left out
        if !tidy(&mut main) {
            let prem = Box::new([(c, values.into_boxed_slice())]);
            let id = self.push(st, main, 0, Origin::Derived { prem }, Box::new([]), Box::new([]), None);
            self.mark(id, marks);
            new.insert(0, id);
        }
        let x = &mut self.clauses[c as usize];
        (x.dead, x.active) = (true, true); // not to be given
        self.stats.split_clauses += 1;
        self.stats.input_clauses += new.len();
        Some(new)
    }

    /// A new name for `part` (its `k` variables numbered `0..`, its clause
    /// form `form`), and its clause `~n | part` at the part's own epsilon
    /// terms, with the marks of the clause split, added to `new`: the name
    /// and the closed values of those terms.
    fn name_part(
        &mut self,
        st: &mut Store,
        part: Vec<Lit>,
        k: u32,
        form: FId,
        marks: Marks,
        new: &mut Vec<u32>,
    ) -> Named {
        let expanded = if self.defs.is_empty() {
            form
        } else {
            expand_defs(st, &self.defs, form, &mut FxHashMap::default())
        };
        let own = own_terms(st, expanded, k);
        let vals = closed_values(st, &own);
        let env = |v: u32| vals.get(v as usize).copied();
        let body = st.subst_form(form, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
        let p = st.sym(&format!("$def{}", self.ndefs), 0, true);
        self.ndefs += 1;
        self.defs.insert(p, (Box::new([]), body));
        let name = st.atom(p, Vec::new());
        let mut lits = vec![(name, false)];
        lits.extend(part);
        let (own, ids) = (own.into_boxed_slice(), (0..k).collect());
        let id = self.push(st, lits, k, Origin::Input, own, ids, Some(Box::new([])));
        self.mark(id, marks);
        new.push(id);
        self.stats.split_parts += 1;
        (name, vals)
    }

    /// Clause `id`, made by a split, takes the marks of the clause split.
    fn mark(&mut self, id: u32, (goal, level, depth): Marks) {
        let c = &mut self.clauses[id as usize];
        (c.goal, c.level, c.depth) = (goal, level, depth);
    }
}

/// The ground literals of a clause, and its other literals in parts that
/// share no variable, each in the order of the clause, the parts in the
/// order of their first literal.
fn parts(st: &Store, lits: &[Lit]) -> (Vec<Lit>, Vec<Vec<Lit>>) {
    fn root(up: &mut [usize], mut i: usize) -> usize {
        while up[i] != i {
            up[i] = up[up[i]];
            i = up[i];
        }
        i
    }
    // literals joined by a variable they share, each to the first of its
    // part
    let mut up: Vec<usize> = (0..lits.len()).collect();
    let mut first: FxHashMap<u32, usize> = FxHashMap::default();
    let mut ground = vec![false; lits.len()];
    let mut vars = Vec::new();
    for (i, &(a, _)) in lits.iter().enumerate() {
        vars.clear();
        for &t in st.atoms[a as usize].args.iter() {
            vars_of(st, t, &mut vars);
        }
        ground[i] = vars.is_empty();
        for &v in &vars {
            match first.get(&v) {
                Some(&j) => {
                    let (r, s) = (root(&mut up, i), root(&mut up, j));
                    up[r.max(s)] = r.min(s);
                }
                None => {
                    first.insert(v, i);
                }
            }
        }
    }
    let mut out: Vec<Lit> = Vec::new();
    let mut parts: Vec<Vec<Lit>> = Vec::new();
    let mut part_of: FxHashMap<usize, usize> = FxHashMap::default();
    for (i, &l) in lits.iter().enumerate() {
        if ground[i] {
            out.push(l);
            continue;
        }
        let r = root(&mut up, i);
        let k = *part_of.entry(r).or_insert_with(|| {
            parts.push(Vec::new());
            parts.len() - 1
        });
        parts[k].push(l);
    }
    (out, parts)
}
