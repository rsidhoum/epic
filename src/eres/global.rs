//! Global subsumption (`gs`), as Vampire's: made clauses, their variables
//! read as constants, so that each atom is a propositional atom (the
//! variable `j` of every clause is the same `xj`), and unit propagation
//! over them, with two watched literals and no search.
//!
//! A new clause `D` loses literals when the clauses `G` held here, with
//! the complements of some literals `F` of `D`, propagate to a conflict:
//! `G` implies `F` propositionally, or `G` with `D` does, when the
//! conflict is `D` itself, all false. Then for every substitution the
//! instances of `G` (with `D`) imply the instance of `F`, as substitution
//! maps atoms to atoms: `F` is a derived clause whose premises are the
//! clauses used, at the values of their own variables (and those of `D`),
//! which `make` justifies as any other. Every clause held is made, so its
//! premises never need making.
//!
//! The engine does not search: a literal that propagation alone does not
//! show unnecessary stays.
//!
//! The same reading gives units (`probe`): a literal whose complement
//! propagates to a conflict, or that holds without assumptions, follows
//! from the clauses used, so at every value of its variables.

use crate::clausify::Lit;
use crate::store::AtomId;
use rustc_hash::{FxHashMap, FxHashSet};

/// The reason of an assumption.
const NONE: u32 = u32::MAX;

/// Values of variables.
const UNSET: i8 = 0;
const TRUE: i8 = 1;
const FALSE: i8 = -1;

/// The made clauses, variables read as constants, for unit propagation. A
/// literal is `2 v + 1` for variable `v` negative, `2 v` positive.
#[derive(Default)]
pub(super) struct Ground {
    var: FxHashMap<AtomId, u32>,
    /// By variable, its atom.
    atoms: Vec<AtomId>,
    clauses: Vec<Box<[u32]>>,
    /// The `eres` clause of each.
    owner: Vec<u32>,
    /// The `eres` clauses added, each once.
    added: FxHashSet<u32>,
    /// By literal, the clauses that watch it.
    watches: Vec<Vec<u32>>,
    /// By variable: its value, and the clause that propagated it, or
    /// `NONE` for an assumption.
    value: Vec<i8>,
    reason: Vec<u32>,
    /// The literals made true, in order; those below `root` hold without
    /// assumptions, those below `head` are propagated.
    trail: Vec<u32>,
    root: usize,
    head: usize,
    /// The clauses held are unsatisfiable without assumptions.
    conflict: bool,
    seen: Vec<bool>,
}

/// A clause shortened: the literals it keeps (by their place in it), and
/// the `eres` clauses that show the others unnecessary.
pub(super) struct Cut {
    pub keep: Vec<usize>,
    pub cone: Vec<u32>,
}

/// Where propagation ended.
enum Prop {
    Done,
    Conflict(u32),
    /// Out of the budget.
    Out,
}

impl Ground {
    /// How many clauses it holds.
    pub fn len(&self) -> usize {
        self.clauses.len()
    }

    /// How many variables (atoms) it has.
    pub fn vars(&self) -> u32 {
        self.atoms.len() as u32
    }

    /// Failed literal probing: if the complement of the literal of
    /// variable `v` with sign `sign` propagates to a conflict, within
    /// `budget` watch visits, that literal follows: the literal, and the
    /// `eres` clauses used. Nothing for a variable with a value without
    /// assumptions.
    pub fn probe(&mut self, v: u32, sign: bool, budget: &mut usize) -> Option<(Lit, Vec<u32>)> {
        if self.conflict || self.value[v as usize] != UNSET {
            return None;
        }
        let l = 2 * v + !sign as u32;
        self.assign(l ^ 1, NONE);
        let found = match self.propagate(budget) {
            Prop::Conflict(c) => Some(self.explain(c).1),
            _ => None,
        };
        self.backtrack();
        found.map(|cone| ((self.atoms[v as usize], sign), cone))
    }

    /// The literals that hold without assumptions, but those that a unit
    /// clause states: each with the `eres` clauses that imply it, if they
    /// are at most `most`. The walk for each stops past `most` clauses, so
    /// that the time is linear in the literals (a long chain of
    /// implications would make it quadratic). None once the clauses held
    /// conflict, as with `probe`: that happens only when their refutation
    /// was dropped, its equality lemmas out of reach.
    pub fn root_units(&mut self, most: usize) -> Vec<(Lit, Vec<u32>)> {
        if self.conflict {
            return Vec::new();
        }
        let mut out = Vec::new();
        for i in 0..self.root {
            let l = self.trail[i];
            let v = l >> 1;
            if self.clauses[self.reason[v as usize] as usize].len() > 1
                && let Some((_, cone)) = self.explain_within(vec![v], None, most)
            {
                out.push(((self.atoms[v as usize], l & 1 == 0), cone));
            }
        }
        out
    }

    /// Add `eres` clause `owner`, of literals `lits`, once. The cone of
    /// clauses that conflict without assumptions, if it makes them
    /// unsatisfiable.
    pub fn add(&mut self, lits: &[Lit], owner: u32) -> Option<Vec<u32>> {
        if self.conflict || !self.added.insert(owner) {
            return None;
        }
        let mut cl: Vec<u32> = lits.iter().map(|&(a, s)| self.lit(a, s)).collect();
        cl.sort_unstable();
        cl.dedup();
        if cl.windows(2).any(|w| w[0] ^ 1 == w[1]) || cl.iter().any(|&l| self.lit_value(l) == TRUE) {
            return None; // a tautology, or true for good
        }
        // the literals not false first: the two watched ones
        cl.sort_by_key(|&l| self.lit_value(l) == FALSE);
        let c = self.clauses.len() as u32;
        let open = cl.iter().take_while(|&&l| self.lit_value(l) != FALSE).count();
        let first = cl[0];
        self.clauses.push(cl.into_boxed_slice());
        self.owner.push(owner);
        match open {
            0 => {
                self.conflict = true;
                Some(self.explain(c).1)
            }
            1 => {
                // a unit at the root: it holds for good, unwatched
                self.assign(first, c);
                match self.propagate(&mut { usize::MAX }) {
                    Prop::Conflict(d) => {
                        self.conflict = true;
                        Some(self.explain(d).1)
                    }
                    _ => {
                        self.root = self.trail.len();
                        None
                    }
                }
            }
            _ => {
                let cl = &self.clauses[c as usize];
                let (w0, w1) = (cl[0], cl[1]);
                self.watches[w0 as usize].push(c);
                self.watches[w1 as usize].push(c);
                None
            }
        }
    }

    /// The literals of clause `lits` that the clauses held need, and the
    /// clauses used, if fewer than all; none if propagation shows nothing
    /// within `budget` watch visits. With no literal left, `lits` is
    /// refuted. A clause held may be shortened too: it implies itself
    /// whole, and the literals it can do without are found one by one.
    pub fn shorten(&mut self, lits: &[Lit], budget: usize) -> Option<Cut> {
        if self.conflict || lits.len() > 64 {
            return None;
        }
        // literals of atoms that no clause has can only stay
        let codes: Vec<Option<u32>> =
            lits.iter().map(|&(a, s)| self.var.get(&a).map(|&v| 2 * v + !s as u32)).collect();
        if codes.iter().all(Option::is_none) {
            return None;
        }
        // a literal true without assumptions is enough
        for (k, &l) in codes.iter().enumerate() {
            if let Some(l) = l
                && self.lit_value(l) == TRUE
            {
                return (lits.len() > 1).then(|| Cut { keep: vec![k], cone: self.explain_var(l >> 1).1 });
            }
        }
        let mut budget = budget;
        let all: Vec<usize> = (0..lits.len()).collect();
        let found = self.refute(&codes, &all, true, &mut budget);
        self.backtrack();
        let found = match found {
            Some((f, true)) if f.keep.len() == lits.len() => {
                // the clauses held imply all of it: without each literal in
                // turn, while they still imply the rest, as Vampire
                // minimizes
                let mut smaller: Option<Cut> = None;
                let mut rest: Vec<usize> = (0..lits.len()).collect();
                for k in 0..lits.len() {
                    if !rest.contains(&k) {
                        continue;
                    }
                    let fewer: Vec<usize> = rest.iter().copied().filter(|&j| j != k).collect();
                    let g = self.refute(&codes, &fewer, false, &mut budget);
                    self.backtrack();
                    if let Some((g, _)) = g {
                        rest = g.keep.clone();
                        smaller = Some(g);
                    } else if budget == 0 {
                        break;
                    }
                }
                smaller
            }
            f => f.map(|f| f.0),
        };
        found.filter(|f| f.keep.len() < lits.len())
    }

    /// Assume the complements of the literals `codes[k]` for `k` in `order`,
    /// one by one, each followed by propagation: the literals of the
    /// conflict reached and its clauses, which imply those literals, with
    /// `true`. If none is reached and `order` is the whole clause, it is
    /// all false: the literals it rests on and the clauses used, which
    /// with the clause imply those literals, with `false`. None if the
    /// budget runs out first. The assumptions stay.
    fn refute(
        &mut self,
        codes: &[Option<u32>],
        order: &[usize],
        whole: bool,
        budget: &mut usize,
    ) -> Option<(Cut, bool)> {
        let mut assumed: Vec<(u32, usize)> = Vec::new();
        let place = |assumed: &[(u32, usize)], v: u32| assumed.iter().find(|a| a.0 == v).map(|a| a.1);
        for &k in order {
            let Some(l) = codes[k] else { continue };
            match self.lit_value(l) {
                FALSE => continue, // its complement follows
                TRUE => {
                    // it follows from the assumptions so far
                    let (vars, cone) = self.explain_var(l >> 1);
                    let mut keep: Vec<usize> = vars.iter().filter_map(|&v| place(&assumed, v)).collect();
                    keep.push(k);
                    keep.sort_unstable();
                    return Some((Cut { keep, cone }, true));
                }
                _ => {}
            }
            assumed.push((l >> 1, k));
            self.assign(l ^ 1, NONE);
            match self.propagate(budget) {
                Prop::Done => {}
                Prop::Out => return None,
                Prop::Conflict(c) => {
                    let (vars, cone) = self.explain(c);
                    let mut keep: Vec<usize> = vars.iter().filter_map(|&v| place(&assumed, v)).collect();
                    keep.sort_unstable();
                    return Some((Cut { keep, cone }, true));
                }
            }
        }
        if !whole {
            return None;
        }
        // the clause is all false: what it rests on, with the literals of
        // atoms that no clause has
        let falsified: Vec<u32> = order.iter().filter_map(|&k| codes[k]).map(|l| l >> 1).collect();
        let (vars, cone) = self.explain_vars(falsified, None);
        let mut keep: Vec<usize> = vars.iter().filter_map(|&v| place(&assumed, v)).collect();
        keep.extend(order.iter().filter(|&&k| codes[k].is_none()));
        keep.sort_unstable();
        Some((Cut { keep, cone }, false))
    }

    /// The variable of atom `a`, new if need be, as a literal of sign `s`.
    fn lit(&mut self, a: AtomId, s: bool) -> u32 {
        let n = self.var.len() as u32;
        let v = *self.var.entry(a).or_insert(n);
        if v == n {
            self.atoms.push(a);
            self.value.push(UNSET);
            self.reason.push(NONE);
            self.seen.push(false);
            self.watches.push(Vec::new());
            self.watches.push(Vec::new());
        }
        2 * v + !s as u32
    }

    fn lit_value(&self, l: u32) -> i8 {
        let v = self.value[(l >> 1) as usize];
        if l & 1 == 1 { -v } else { v }
    }

    /// Make literal `l` true, propagated by clause `c` (`NONE`: assumed).
    fn assign(&mut self, l: u32, c: u32) {
        let v = (l >> 1) as usize;
        self.value[v] = if l & 1 == 1 { FALSE } else { TRUE };
        self.reason[v] = c;
        self.trail.push(l);
    }

    /// Unit propagation of the trail from `head`, each watch visited
    /// taken from `budget`.
    fn propagate(&mut self, budget: &mut usize) -> Prop {
        while self.head < self.trail.len() {
            let false_lit = self.trail[self.head] ^ 1;
            self.head += 1;
            let mut ws = std::mem::take(&mut self.watches[false_lit as usize]);
            let (mut i, mut j) = (0, 0);
            let mut result = Prop::Done;
            while i < ws.len() {
                if *budget == 0 {
                    result = Prop::Out;
                    break;
                }
                *budget -= 1;
                let c = ws[i];
                i += 1;
                let cl = &mut self.clauses[c as usize];
                if cl[0] == false_lit {
                    cl.swap(0, 1);
                }
                let first = cl[0];
                let value = &self.value;
                let lit_value = |l: u32| {
                    let v = value[(l >> 1) as usize];
                    if l & 1 == 1 { -v } else { v }
                };
                if lit_value(first) == TRUE {
                    ws[j] = c;
                    j += 1;
                    continue;
                }
                if let Some(k) = (2..cl.len()).find(|&k| lit_value(cl[k]) != FALSE) {
                    cl.swap(1, k);
                    let w = cl[1];
                    self.watches[w as usize].push(c);
                    continue;
                }
                ws[j] = c;
                j += 1;
                if lit_value(first) == FALSE {
                    result = Prop::Conflict(c);
                    break;
                }
                self.assign(first, c);
            }
            // the watches not visited stay
            while i < ws.len() {
                ws[j] = ws[i];
                (i, j) = (i + 1, j + 1);
            }
            ws.truncate(j);
            self.watches[false_lit as usize] = ws;
            if !matches!(result, Prop::Done) {
                return result;
            }
        }
        Prop::Done
    }

    /// Undo every assumption and what it propagated.
    fn backtrack(&mut self) {
        for &l in &self.trail[self.root..] {
            self.value[(l >> 1) as usize] = UNSET;
        }
        self.trail.truncate(self.root);
        self.head = self.root;
    }

    /// Why clause `c` is all false: the assumed variables it rests on, and
    /// the `eres` clauses used, `c` among them.
    fn explain(&mut self, c: u32) -> (Vec<u32>, Vec<u32>) {
        let vars = self.clauses[c as usize].iter().map(|&l| l >> 1).collect();
        self.explain_vars(vars, Some(c))
    }

    /// Why variable `v` has its value.
    fn explain_var(&mut self, v: u32) -> (Vec<u32>, Vec<u32>) {
        self.explain_vars(vec![v], None)
    }

    /// Why the variables `todo` have their values, with clause `first`:
    /// the assumed variables they rest on, and the `eres` clauses used.
    fn explain_vars(&mut self, todo: Vec<u32>, first: Option<u32>) -> (Vec<u32>, Vec<u32>) {
        self.explain_within(todo, first, usize::MAX).expect("no limit")
    }

    /// As `explain_vars`, if it uses at most `most` clauses: the walk
    /// stops past them. Each variable met adds its own reason, so without
    /// `first` the clauses counted are distinct.
    fn explain_within(
        &mut self,
        mut todo: Vec<u32>,
        first: Option<u32>,
        most: usize,
    ) -> Option<(Vec<u32>, Vec<u32>)> {
        let mut used: Vec<u32> = first.into_iter().collect();
        let mut assumed = Vec::new();
        let mut touched = Vec::new();
        while let Some(v) = todo.pop() {
            if self.seen[v as usize] {
                continue;
            }
            self.seen[v as usize] = true;
            touched.push(v);
            match self.reason[v as usize] {
                NONE => assumed.push(v),
                c => {
                    used.push(c);
                    if used.len() > most {
                        break;
                    }
                    todo.extend(self.clauses[c as usize].iter().map(|&l| l >> 1).filter(|&w| w != v));
                }
            }
        }
        for v in touched {
            self.seen[v as usize] = false;
        }
        if used.len() > most {
            return None;
        }
        used.sort_unstable();
        used.dedup();
        Some((assumed, used.into_iter().map(|c| self.owner[c as usize]).collect()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Literals over atoms 1.., `-a` negative.
    fn lits(xs: &[i32]) -> Vec<Lit> {
        xs.iter().map(|&x| (x.unsigned_abs(), x > 0)).collect()
    }

    fn ground(clauses: &[&[i32]]) -> Ground {
        let mut g = Ground::default();
        for (i, c) in clauses.iter().enumerate() {
            assert!(g.add(&lits(c), i as u32).is_none());
        }
        g
    }

    #[test]
    fn a_literal_that_propagation_refutes_goes() {
        // 3 | 2 and ~3 | 2 give 2: 1 | 2 needs 2 only
        let mut g = ground(&[&[3, 2], &[-3, 2]]);
        let cut = g.shorten(&lits(&[1, 2]), 1000).unwrap();
        assert_eq!((cut.keep, cut.cone), (vec![1], vec![0, 1]));
        // nothing to cut, and the state is back at the root
        assert!(g.shorten(&lits(&[4, -2]), 1000).is_none());
        assert!(g.shorten(&lits(&[1, 2]), 1000).is_some());
    }

    #[test]
    fn root_literals_count() {
        // 5, ~6 and 8 hold: 6 | 7 needs 7 only, 7 | 8 needs 8 only
        let mut g = ground(&[&[5], &[-6], &[-5, 8]]);
        let cut = g.shorten(&lits(&[6, 7]), 1000).unwrap();
        assert_eq!((cut.keep, cut.cone), (vec![1], vec![1]));
        let cut = g.shorten(&lits(&[7, 8]), 1000).unwrap();
        assert_eq!((cut.keep, cut.cone), (vec![1], vec![0, 2]));
        // all false: refuted
        let cut = g.shorten(&lits(&[6, -8]), 1000).unwrap();
        assert!(cut.keep.is_empty());
        assert_eq!(cut.cone, vec![0, 1, 2]);
    }

    #[test]
    fn the_clause_itself_may_be_a_premise() {
        // 2 | 1 with ~1 | 2 is 2: assuming ~2 makes 1 false
        let mut g = ground(&[&[-1, 2]]);
        let cut = g.shorten(&lits(&[2, 1]), 1000).unwrap();
        assert_eq!((cut.keep, cut.cone), (vec![0], vec![0]));
        // in the other order ~1 propagates nothing, and 2 is assumed too
        assert!(g.shorten(&lits(&[1, 2]), 1000).is_none());
    }

    #[test]
    fn a_clause_held_is_shortened() {
        // 1 | 2 held, with ~1 | 2: 2 alone; and 5 | 6 | 7 with ~5, ~7
        // added later: 6 alone, true at the root by the clause itself
        let mut g = ground(&[&[1, 2], &[-1, 2], &[5, 6, 7]]);
        let cut = g.shorten(&lits(&[1, 2]), 1000).unwrap();
        assert_eq!((cut.keep, cut.cone), (vec![1], vec![0, 1]));
        assert!(g.add(&lits(&[-5]), 3).is_none() && g.add(&lits(&[-7]), 4).is_none());
        let cut = g.shorten(&lits(&[5, 6, 7]), 1000).unwrap();
        assert_eq!((cut.keep, cut.cone), (vec![1], vec![2, 3, 4]));
    }

    #[test]
    fn a_clause_implied_whole_is_minimized() {
        // with ~1 first, x is true and ~2 conflicts with ~x | 2 through
        // both; ~2 alone conflicts too
        let mut g = ground(&[&[1, 9], &[-9, 2], &[2, 9]]);
        let cut = g.shorten(&lits(&[1, 2]), 1000).unwrap();
        assert_eq!(cut.keep, vec![1]);
        assert_eq!(cut.cone, vec![1, 2]);
    }

    #[test]
    fn an_unsatisfiable_set_gives_its_cone() {
        let mut g = ground(&[&[1, 2], &[-1, 2], &[7]]);
        assert_eq!(g.add(&lits(&[-2]), 3), Some(vec![0, 1, 3]));
        assert!(g.shorten(&lits(&[1, 3]), 1000).is_none());
        assert!(g.add(&lits(&[4]), 4).is_none());
    }

    #[test]
    fn units_are_probed() {
        // 1 | 2, ~1 | 3, ~2 | 3, ~3 | 4: probing 3 fails; 4 then holds
        let mut g = ground(&[&[1, 2], &[-1, 3], &[-2, 3], &[-3, 4]]);
        let mut budget = 1000;
        assert!(g.probe(0, true, &mut budget).is_none() && g.probe(0, false, &mut budget).is_none());
        assert_eq!(g.probe(2, true, &mut budget), Some(((3, true), vec![0, 1, 2])));
        assert!(g.root_units(64).is_empty());
        assert!(g.add(&lits(&[3]), 4).is_none());
        assert_eq!(g.root_units(64), vec![((4, true), vec![3, 4])]);
        assert!(g.probe(2, false, &mut budget).is_none());
    }

    /// A chain of implications from a unit: the root units with at most
    /// `most` clauses in their cone, each found in at most `most` steps.
    #[test]
    fn root_units_of_a_chain() {
        let mut g = Ground::default();
        assert!(g.add(&lits(&[1]), 0).is_none());
        for i in 1..20_000 {
            assert!(g.add(&lits(&[-i, i + 1]), i as u32).is_none());
        }
        let units = g.root_units(64);
        assert_eq!(units.len(), 63);
        assert!(
            units.iter().enumerate().all(|(k, (l, cone))| *l == (k as u32 + 2, true) && cone.len() == k + 2)
        );
        assert_eq!(g.root_units(3), units[..2].to_vec());
    }

    #[test]
    fn the_budget_bounds_propagation() {
        // 5 follows; 1 is an atom of no clause
        let mut g = ground(&[&[-2, 3], &[-3, 4], &[-4, 5], &[2, 5]]);
        assert!(g.shorten(&lits(&[1, 5]), 2).is_none());
        assert_eq!(g.shorten(&lits(&[1, 5]), 100).unwrap().keep, vec![1]);
    }
}
