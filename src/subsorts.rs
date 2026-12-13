//! Sorts inferred on a problem that has none, as Vampire infers them for
//! its finite models and iProver for its subtypes.
//!
//! A place is the value of a function or epsilon symbol, `(f, 0)`, or the
//! i-th argument of a function, epsilon or predicate symbol, `(f, i)`.
//! Places that one term may fill are of one sort: a variable is joined
//! with every place it fills, a term `f(..)` with the place it fills, and
//! the two sides of an equation with each other (`=` has no places of its
//! own). The sorts are the classes of this union. In the body of the
//! epsilon type K, the variable `Xj` is the place `(eps_K, j)`: X0 is the
//! value, Xj the j-th parameter. So an epsilon term has the sort of the
//! places its variable fills, and its parameters those of the places
//! where they stand. Every formula read is well-sorted: each variable,
//! each place and both sides of each equation have one sort.
//!
//! The sorts only choose which closed terms a search tries: a critical
//! formula `A(t) => A(eps x. A)` holds for every closed `t`, whatever its
//! sort. A structure found with a domain per sort becomes one with a
//! single domain before `model::check` (`map_back`): an argument outside
//! the domain of the sort of its place reads as an element of that sort.
//! Every clause true in the structure per sort is then true in the
//! single one, as long as no positive equation has a variable side in a
//! sort whose domain is not the whole one. A wrong sort can only cost a
//! model, never a wrong answer: the model is checked anyway.
//!
//! Nothing here changes the store: the sorts of a strategy are its own.

use crate::store::{AtomId, FId, FNode, Store, SymId, TermId, TermNode};
use rustc_hash::{FxHashMap, FxHashSet};

/// The sorts of a problem.
pub struct Subsorts {
    /// The sort of each place: `(f, 0)` the value of a function or
    /// epsilon symbol, `(f, i)` its i-th argument or a predicate's.
    place: FxHashMap<(SymId, u32), u32>,
    /// The number of sorts.
    count: usize,
}

impl Subsorts {
    /// The sorts of the closed formulas `forms` (the input formulas) and of
    /// the bodies of every epsilon type of the store, each read once. Every
    /// type is made by the translation, so every epsilon term that a
    /// search meets has its sort: that of the value of its symbol.
    pub fn of_formulas(st: &Store, forms: impl IntoIterator<Item = FId>) -> Subsorts {
        let mut b = Builder::new(st);
        for f in forms {
            b.form(f, Scope::Closed);
        }
        for ty in &st.types {
            // a quantifier whose variable fills no place has a sort too
            for j in 0..=ty.nparams {
                b.node(ty.sym, j);
            }
            b.form(ty.body, Scope::Type(ty.sym));
        }
        b.finish()
    }

    /// The sort of the place `(f, i)`, if a formula read has it.
    pub fn place(&self, f: SymId, i: u32) -> Option<u32> {
        self.place.get(&(f, i)).copied()
    }

    /// The sort of a term: that of the value of its symbol; none for a
    /// variable, or a symbol that no formula read has.
    pub fn of_term(&self, st: &Store, t: TermId) -> Option<u32> {
        match &st.terms[t as usize].node {
            TermNode::App(f, _) => self.place(*f, 0),
            TermNode::Var(_) => None,
        }
    }

    /// The number of sorts.
    pub fn count(&self) -> usize {
        self.count
    }
}

/// The table of a symbol on one domain `0..n`, from its `table` with a
/// domain per sort: entry `d` is that of `(maps[0][d0], maps[1][d1], ..)`,
/// where `maps[j]` takes each element to one of the sort of argument j
/// and leaves that sort's own elements as they are. Tables are in mixed
/// radix, as `model::Structure` has them.
pub fn map_back<T: Copy>(n: u32, table: &[T], maps: &[Vec<u32>]) -> Vec<T> {
    let n = n as usize;
    (0..table.len())
        .map(|i| {
            let (mut rest, mut at, mut weight) = (i, 0, 1);
            for map in maps {
                at += map[rest % n] as usize * weight;
                rest /= n;
                weight *= n;
            }
            table[at]
        })
        .collect()
}

/// Where a variable stands: in a closed formula it has no place; in the
/// body of an epsilon type, `Xj` is the place `(eps_K, j)`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Scope {
    Closed,
    Type(SymId),
}

/// The union of places as the formulas are read.
struct Builder<'s> {
    st: &'s Store,
    eq: Option<SymId>,
    /// The node of each place, and the place of each node.
    nodes: FxHashMap<(SymId, u32), u32>,
    places: Vec<(SymId, u32)>,
    /// The union-find over the nodes: a class's root is its first node.
    parent: Vec<u32>,
    /// What was read already, by scope (a closed term in any).
    forms: FxHashSet<(Scope, FId)>,
    terms: FxHashSet<(Scope, TermId)>,
}

impl<'s> Builder<'s> {
    fn new(st: &'s Store) -> Self {
        Builder {
            st,
            eq: st.find_sym("=", 2, true),
            nodes: FxHashMap::default(),
            places: Vec::new(),
            parent: Vec::new(),
            forms: FxHashSet::default(),
            terms: FxHashSet::default(),
        }
    }

    /// The node of the place `(f, i)`, made if new.
    fn node(&mut self, f: SymId, i: u32) -> u32 {
        let next = self.places.len() as u32;
        let x = *self.nodes.entry((f, i)).or_insert(next);
        if x == next {
            self.places.push((f, i));
            self.parent.push(x);
        }
        x
    }

    fn find(&mut self, mut x: u32) -> u32 {
        while self.parent[x as usize] != x {
            let up = self.parent[self.parent[x as usize] as usize];
            self.parent[x as usize] = up;
            x = up;
        }
        x
    }

    fn join(&mut self, a: u32, b: u32) {
        let (a, b) = (self.find(a), self.find(b));
        self.parent[a.max(b) as usize] = a.min(b);
    }

    fn form(&mut self, f: FId, scope: Scope) {
        if !self.forms.insert((scope, f)) {
            return;
        }
        let st = self.st;
        match &st.forms[f as usize] {
            FNode::True | FNode::False => {}
            FNode::Atom(a) => self.atom(*a, scope),
            FNode::Not(a) => self.form(*a, scope),
            FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| self.form(x, scope)),
            FNode::Imp(a, b) | FNode::Iff(a, b) => {
                self.form(*a, scope);
                self.form(*b, scope);
            }
        }
    }

    fn atom(&mut self, a: AtomId, scope: Scope) {
        let st = self.st;
        let info = &st.atoms[a as usize];
        if Some(info.pred) == self.eq {
            let (x, y) = (self.term(info.args[0], scope), self.term(info.args[1], scope));
            if let (Some(x), Some(y)) = (x, y) {
                self.join(x, y);
            }
            return;
        }
        for (j, &t) in info.args.iter().enumerate() {
            let place = self.node(info.pred, j as u32 + 1);
            if let Some(x) = self.term(t, scope) {
                self.join(place, x);
            }
        }
    }

    /// The node of the place a term has: that of the value of its symbol,
    /// or the place a variable is.
    fn term(&mut self, t: TermId, scope: Scope) -> Option<u32> {
        let st = self.st;
        match &st.terms[t as usize].node {
            TermNode::Var(v) => match scope {
                Scope::Type(eps) => Some(self.node(eps, *v)),
                Scope::Closed => None,
            },
            TermNode::App(f, args) => {
                let value = self.node(*f, 0);
                let at = if st.is_ground(t) { Scope::Closed } else { scope };
                if self.terms.insert((at, t)) {
                    for (j, &a) in args.iter().enumerate() {
                        let place = self.node(*f, j as u32 + 1);
                        if let Some(x) = self.term(a, scope) {
                            self.join(place, x);
                        }
                    }
                }
                Some(value)
            }
        }
    }

    /// The sorts, numbered in the order of their first place.
    fn finish(mut self) -> Subsorts {
        let mut number = vec![u32::MAX; self.places.len()];
        let mut count = 0;
        let mut place = FxHashMap::default();
        for x in 0..self.places.len() as u32 {
            let root = self.find(x) as usize;
            if number[root] == u32::MAX {
                number[root] = count;
                count += 1;
            }
            place.insert(self.places[x as usize], number[root]);
        }
        Subsorts { place, count: count as usize }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::problem::Problem;
    use std::path::Path;

    fn example(name: &str) -> (Store, Problem) {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples").join(name);
        let (statements, sorts) = crate::problem::load(&file, None, false).ok().unwrap();
        let mut st = Store::new();
        let problem = Problem::new("example".into(), statements, sorts, &mut st).ok().unwrap();
        (st, problem)
    }

    fn of_inputs(st: &Store, problem: &Problem) -> Subsorts {
        Subsorts::of_formulas(st, problem.inputs.iter().map(|i| i.form))
    }

    /// Each argument of each atom of the inputs and of the bodies has the
    /// sort of its place.
    fn well_sorted(st: &Store, s: &Subsorts) {
        for info in &st.atoms {
            if st.syms[info.pred as usize].name == "=" {
                continue;
            }
            for (j, &t) in info.args.iter().enumerate() {
                if st.is_var(t).is_none() {
                    assert_eq!(s.of_term(st, t), s.place(info.pred, j as u32 + 1), "{}", st.show_term(t));
                }
            }
        }
    }

    /// In sorts-herbrand.p, a and b fill the first place of p and q, c the
    /// second place of p and that of r: two sorts.
    #[test]
    fn places_filled_by_one_variable_have_one_sort() {
        let (mut st, problem) = example("sorts-herbrand.p");
        let s = of_inputs(&st, &problem);
        let (p, q, r) = (st.sym("p", 2, true), st.sym("q", 1, true), st.sym("r", 1, true));
        let (a, b, c) = (st.sym("a", 0, false), st.sym("b", 0, false), st.sym("c", 0, false));
        assert_eq!(s.count(), 2);
        assert_eq!(s.place(p, 1), s.place(q, 1));
        assert_eq!(s.place(p, 1), s.place(a, 0));
        assert_eq!(s.place(p, 1), s.place(b, 0));
        assert_eq!(s.place(p, 2), s.place(r, 1));
        assert_eq!(s.place(p, 2), s.place(c, 0));
        assert_ne!(s.place(p, 1), s.place(p, 2));
        well_sorted(&st, &s);
    }

    /// In herbrand-fof.p, the epsilon term of each `? [X]` has the sort of
    /// the places where X stands: r's first and s's two places are apart.
    #[test]
    fn an_epsilon_term_has_the_sort_of_its_variable() {
        let (mut st, problem) = example("herbrand-fof.p");
        let s = of_inputs(&st, &problem);
        let (r, s2, p) = (st.sym("r", 2, true), st.sym("s", 2, true), st.sym("p", 1, true));
        assert_eq!(s.place(r, 1), s.place(p, 1));
        assert_ne!(s.place(r, 1), s.place(r, 2));
        assert_ne!(s.place(s2, 1), s.place(s2, 2));
        assert_ne!(s.place(r, 1), s.place(s2, 1));
        let mut epsilon = 0;
        for t in 0..st.terms.len() as TermId {
            if st.is_ground(t) && st.eps_type(t).is_some() {
                assert!(s.of_term(&st, t).is_some());
                epsilon += 1;
            }
        }
        assert!(epsilon >= 3, "{epsilon}");
        well_sorted(&st, &s);
    }

    /// The map back reads an argument outside its sort as the element of
    /// that sort the map gives.
    #[test]
    fn the_map_back_reads_each_argument_in_its_sort() {
        // p over 3 elements, where the sort of argument 0 has 0 and 1 and
        // that of argument 1 only 2: p(1, 2) alone is true
        let mut table = vec![false; 9];
        table[1 + 2 * 3] = true;
        let maps = [vec![0, 1, 0], vec![2, 2, 2]];
        let back = map_back(3, &table, &maps);
        let truth: Vec<usize> = (0..9).filter(|&i| back[i]).collect();
        assert_eq!(truth, vec![1, 1 + 3, 1 + 6]);
    }
}
