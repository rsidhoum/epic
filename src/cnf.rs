//! Incremental polarity-aware (Plaisted-Greenbaum) CNF encoding of closed
//! formulas.
//!
//! Every closed atom has exactly one propositional variable. A compound
//! formula gets at most one definition variable `v`; the clauses for
//! `v -> f` and `f -> v` are emitted separately, only when the formula is
//! used in the corresponding polarity. A model of the clauses, restricted
//! to the atoms, satisfies every asserted formula.

use crate::store::{AtomId, FId, FNode, Store};
use rustc_hash::FxHashMap;

const POS: u8 = 1;
const NEG: u8 = 2;

fn flip(pol: u8) -> u8 {
    match pol {
        POS => NEG,
        NEG => POS,
        p => p,
    }
}

#[derive(Default)]
pub struct Encoder {
    atom_var: FxHashMap<AtomId, i32>,
    def: FxHashMap<FId, (i32, u8)>,
    pub nvars: i32,
    true_var: i32,
    /// Clauses emitted and not yet taken by the caller.
    pub out: Vec<Vec<i32>>,
    /// Atoms that received a variable and were not yet taken by the caller.
    pub new_atoms: Vec<AtomId>,
    pub nclauses: usize,
}

impl Encoder {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn new_var(&mut self) -> i32 {
        self.nvars += 1;
        self.nvars
    }

    /// The variable of a closed atom, if it occurs in the clauses.
    pub fn atom_var(&self, a: AtomId) -> Option<i32> {
        self.atom_var.get(&a).copied()
    }

    pub fn natoms(&self) -> usize {
        self.atom_var.len()
    }

    pub fn emit(&mut self, mut c: Vec<i32>) {
        c.sort_unstable_by_key(|l| (l.abs(), *l));
        c.dedup();
        if c.windows(2).any(|w| w[0] == -w[1]) {
            return; // tautology
        }
        self.nclauses += 1;
        self.out.push(c);
    }

    fn tv(&mut self) -> i32 {
        if self.true_var == 0 {
            self.true_var = self.new_var();
            let t = self.true_var;
            self.emit(vec![t]);
        }
        self.true_var
    }

    /// A literal standing for `f`, with definition clauses for the given
    /// polarity (POS: literal implies f; NEG: f implies literal).
    fn lit(&mut self, st: &Store, f: FId, pol: u8) -> i32 {
        match &st.forms[f as usize] {
            FNode::True => self.tv(),
            FNode::False => -self.tv(),
            FNode::Atom(a) => match self.atom_var.get(a) {
                Some(&v) => v,
                None => {
                    let v = self.new_var();
                    self.atom_var.insert(*a, v);
                    self.new_atoms.push(*a);
                    v
                }
            },
            FNode::Not(a) => -self.lit(st, *a, flip(pol)),
            node => {
                let (v, done) = match self.def.get(&f) {
                    Some(&d) => d,
                    None => (self.new_var(), 0),
                };
                let need = pol & !done;
                self.def.insert(f, (v, done | pol));
                if need == 0 {
                    return v;
                }
                match node {
                    FNode::And(xs) => {
                        if need & POS != 0 {
                            for &x in xs.iter() {
                                let l = self.lit(st, x, POS);
                                self.emit(vec![-v, l]);
                            }
                        }
                        if need & NEG != 0 {
                            let mut c = vec![v];
                            for &x in xs.iter() {
                                c.push(-self.lit(st, x, NEG));
                            }
                            self.emit(c);
                        }
                    }
                    FNode::Or(xs) => {
                        if need & POS != 0 {
                            let mut c = vec![-v];
                            for &x in xs.iter() {
                                c.push(self.lit(st, x, POS));
                            }
                            self.emit(c);
                        }
                        if need & NEG != 0 {
                            for &x in xs.iter() {
                                let l = self.lit(st, x, NEG);
                                self.emit(vec![v, -l]);
                            }
                        }
                    }
                    FNode::Imp(a, b) => {
                        if need & POS != 0 {
                            let la = self.lit(st, *a, NEG);
                            let lb = self.lit(st, *b, POS);
                            self.emit(vec![-v, -la, lb]);
                        }
                        if need & NEG != 0 {
                            let la = self.lit(st, *a, POS);
                            let lb = self.lit(st, *b, NEG);
                            self.emit(vec![v, la]);
                            self.emit(vec![v, -lb]);
                        }
                    }
                    FNode::Iff(a, b) => {
                        let la = self.lit(st, *a, POS | NEG);
                        let lb = self.lit(st, *b, POS | NEG);
                        if need & POS != 0 {
                            self.emit(vec![-v, -la, lb]);
                            self.emit(vec![-v, la, -lb]);
                        }
                        if need & NEG != 0 {
                            self.emit(vec![v, la, lb]);
                            self.emit(vec![v, -la, -lb]);
                        }
                    }
                    _ => unreachable!(),
                }
                v
            }
        }
    }

    /// Literals whose disjunction is implied by `f` being true (`want`) or
    /// false (`!want`), flattening the top-level disjunctive structure.
    fn disjuncts(&mut self, st: &Store, f: FId, want: bool, c: &mut Vec<i32>) {
        match (&st.forms[f as usize], want) {
            (FNode::Not(a), _) => self.disjuncts(st, *a, !want, c),
            (FNode::Or(xs), true) => {
                for &x in xs.iter() {
                    self.disjuncts(st, x, true, c);
                }
            }
            (FNode::And(xs), false) => {
                for &x in xs.iter() {
                    self.disjuncts(st, x, false, c);
                }
            }
            (FNode::Imp(a, b), true) => {
                // each side one literal: critical formulas chain, the
                // consequent of one the antecedent of the next, and their
                // shared definitions let unit propagation follow the chain
                let x = self.lit(st, *a, NEG);
                c.push(-x);
                let y = self.lit(st, *b, POS);
                c.push(y);
            }
            (_, true) => {
                let l = self.lit(st, f, POS);
                c.push(l);
            }
            (_, false) => {
                let l = self.lit(st, f, NEG);
                c.push(-l);
            }
        }
    }

    /// Assert that `f` is true (`want`) or false. An optional guard literal
    /// is added to every clause, so that `guard -> assertion`.
    pub fn assert(&mut self, st: &Store, f: FId, want: bool, guard: Option<i32>) {
        match (&st.forms[f as usize], want) {
            (FNode::Not(a), _) => self.assert(st, *a, !want, guard),
            (FNode::And(xs), true) => {
                for &x in xs.iter() {
                    self.assert(st, x, true, guard);
                }
            }
            (FNode::Or(xs), false) => {
                for &x in xs.iter() {
                    self.assert(st, x, false, guard);
                }
            }
            (FNode::Imp(a, b), false) => {
                self.assert(st, *a, true, guard);
                self.assert(st, *b, false, guard);
            }
            (FNode::Or(_), true) => {
                // through its definition, a unit: critical formulas about
                // it then follow by unit propagation
                let mut c = Vec::new();
                if let Some(g) = guard {
                    c.push(-g);
                }
                c.push(self.lit(st, f, POS));
                self.emit(c);
            }
            _ => {
                let mut c = Vec::new();
                if let Some(g) = guard {
                    c.push(-g);
                }
                self.disjuncts(st, f, want, &mut c);
                self.emit(c);
            }
        }
    }
}
