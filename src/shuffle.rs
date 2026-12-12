//! Shuffling the input (`--shuffle SEED`): the order of the formulas, and
//! in each formula the order of the operands of `&`, `|` and `<=>` (the
//! literals of a clause among them), drawn from the seed. The same seed
//! gives the same order. A search that depends on the order of its input
//! may then find another proof, or none: this shows how much it does.
//!
//! The reordered formula is equivalent to the one of the input, which
//! each statement keeps (`Statement::written`): a proof cites that one.
//! Terms are left as they are: an epsilon term is its formula, and
//! reordering one occurrence would make it another term.

use crate::hol::{DEFINITIONS, EXTENSIONALITY, TEMPLATES};
use crate::tptp::{EQUALITY_AXIOMS, PForm, Statement, Written};
use std::sync::Arc;

/// A small generator of pseudo-random numbers (splitmix64).
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below `n`, which is not 0.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// Fisher-Yates.
    fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            xs.swap(i, self.below(i + 1));
        }
    }
}

/// Shuffles the statements of the input and their formulas. εpic's own
/// axioms (those of the higher-order encoding) keep their place and their
/// formula: other parts of εpic read their shape.
pub fn input(statements: &mut [Statement], seed: u64) {
    let mut random = Random(seed);
    let own = |s: &Statement| [EQUALITY_AXIOMS, DEFINITIONS, EXTENSIONALITY, TEMPLATES].contains(&&*s.file);
    let places: Vec<usize> = (0..statements.len()).filter(|&k| !own(&statements[k])).collect();
    let mut order = places.clone();
    random.shuffle(&mut order);
    let mut moved: Vec<Statement> = order.iter().map(|&k| statements[k].clone()).collect();
    for (s, &k) in moved.iter_mut().zip(&order) {
        let written = Written { index: k, form: s.form.clone() };
        form(&mut s.form, &mut random);
        s.written = Some(Arc::new(written));
    }
    for (s, &k) in moved.into_iter().zip(&places) {
        statements[k] = s;
    }
}

fn form(f: &mut PForm, random: &mut Random) {
    match f {
        PForm::True | PForm::False | PForm::Atom(..) | PForm::Eq(..) => {}
        PForm::Not(a) | PForm::Forall(_, a) | PForm::Exists(_, a) => form(a, random),
        PForm::And(xs) | PForm::Or(xs) => {
            random.shuffle(xs);
            xs.iter_mut().for_each(|x| form(x, random));
        }
        PForm::Imp(a, b) => {
            form(a, random);
            form(b, random);
        }
        PForm::Iff(a, b) => {
            if random.next() & 1 == 1 {
                std::mem::swap(a, b);
            }
            form(a, random);
            form(b, random);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tptp::{PTerm, Role, show_formula};

    fn statement(name: &str, form: PForm) -> Statement {
        let (role, role_name, file) = (Role::Axiom, "axiom".into(), Arc::from("p"));
        Statement { name: name.into(), role, form, role_name, cnf: true, file, thf: None, written: None }
    }

    fn atom(p: &str) -> PForm {
        PForm::Atom(p.into(), vec![PTerm::Var("X".into())])
    }

    #[test]
    fn the_seed_gives_the_order_and_the_input_is_kept() {
        let clause = |n: &str| statement(n, PForm::Or(["p", "q", "r", "s"].map(atom).to_vec()));
        let problem: Vec<Statement> = ["a", "b", "c", "d", "e"].iter().map(|n| clause(n)).collect();
        let shuffled = |seed| {
            let mut statements = problem.clone();
            input(&mut statements, seed);
            statements
        };
        let names = |ss: &[Statement]| ss.iter().map(|s| s.name.clone()).collect::<Vec<_>>();
        let forms = |ss: &[Statement]| ss.iter().map(|s| show_formula(&s.form)).collect::<Vec<_>>();
        let (one, two) = (shuffled(1), shuffled(1));
        assert_eq!((names(&one), forms(&one)), (names(&two), forms(&two)));
        assert!((2..10).any(|seed| names(&shuffled(seed)) != names(&one)));
        // some clause has its literals in another order
        assert!(one.iter().any(|s| show_formula(&s.form) != show_formula(s.written_form())));
        for s in &one {
            let w = s.written.as_ref().unwrap();
            assert_eq!(problem[w.index].name, s.name);
            assert_eq!(show_formula(&w.form), show_formula(&problem[w.index].form));
        }
    }
}
