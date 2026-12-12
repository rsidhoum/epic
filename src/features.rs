//! Features of a problem and its class, as E and iProver compute them to
//! pick their strategies.
//!
//! The features count the statements as the input has them (not εpic's own
//! axioms) and the clauses that a classical prover would make of them, by
//! Skolemization and distribution. Nothing is built: the counts follow from
//! the formulas (saturating), so that this stays cheap on any input.
//!
//! The class is a string of seven letters, one per property, as E's:
//! 1. F first-order, H higher-order;
//! 2. the axiom clauses: U all unit, H all Horn, G general;
//! 3. the goal clauses (the negated conjecture): U, H, G as 2, N no goal;
//! 4. equality: N none, S some, P pure (every atom is an equation);
//! 5. E effectively propositional (no function symbol but constants,
//!    after Skolemization), F otherwise;
//! 6. the goal clauses: G ground, N with variables;
//! 7. size: S fewer than 100 atoms, M fewer than 1000, L more.

use crate::hol::{DEFINITIONS, EXTENSIONALITY, TEMPLATES};
use crate::tptp::{EQUALITY_AXIOMS, PForm, PTerm, Role, Statement, free_vars};
use rustc_hash::FxHashSet;
use std::fmt;

/// The clauses of a formula by distribution: how many, their literals,
/// the most literals and the most positive literals in one of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Shape {
    clauses: u64,
    lits: u64,
    width: u64,
    positive: u64,
}

/// No clause: a true formula.
const TRUE: Shape = Shape { clauses: 0, lits: 0, width: 0, positive: 0 };
/// The empty clause: a false formula.
const FALSE: Shape = Shape { clauses: 1, lits: 0, width: 0, positive: 0 };

fn and(a: Shape, b: Shape) -> Shape {
    Shape {
        clauses: a.clauses.saturating_add(b.clauses),
        lits: a.lits.saturating_add(b.lits),
        width: a.width.max(b.width),
        positive: a.positive.max(b.positive),
    }
}

/// Every clause of `a` joined with every clause of `b`.
fn or(a: Shape, b: Shape) -> Shape {
    if a.clauses == 0 || b.clauses == 0 {
        return TRUE;
    }
    Shape {
        clauses: a.clauses.saturating_mul(b.clauses),
        lits: a.lits.saturating_mul(b.clauses).saturating_add(b.lits.saturating_mul(a.clauses)),
        width: a.width.saturating_add(b.width),
        positive: a.positive.saturating_add(b.positive),
    }
}

/// Where a subformula occurs: as written, negated, or both (under `<=>`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pol {
    Pos,
    Neg,
    Both,
}

impl Pol {
    fn flip(self) -> Pol {
        match self {
            Pol::Pos => Pol::Neg,
            Pol::Neg => Pol::Pos,
            Pol::Both => Pol::Both,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Features {
    pub higher_order: bool,
    /// The statements of the input, those that are axioms, and those that
    /// are conjectures or negated conjectures.
    pub formulas: usize,
    pub axioms: usize,
    pub goals: usize,
    /// The clauses of the axioms, and of the goal: the negated conjecture
    /// clauses and the negation of the conjectures together.
    axiom_clauses: Shape,
    goal_clauses: Shape,
    /// Atom occurrences, equations among them.
    pub atoms: u64,
    pub equalities: u64,
    /// Distinct symbols: predicates (not equality), functions of at least
    /// one argument, constants.
    pub predicates: usize,
    pub functions: usize,
    pub constants: usize,
    /// The most arguments of a function symbol.
    pub arity: usize,
    /// The deepest term: a variable or a constant has depth 1.
    pub depth: usize,
    /// Skolemization would make a function of some variable, or the input
    /// has epsilon terms.
    skolem: bool,
    /// The goal clauses have variables.
    goal_vars: bool,
}

impl Features {
    pub fn new(statements: &[Statement], higher_order: bool) -> Features {
        let own = [EQUALITY_AXIOMS, DEFINITIONS, EXTENSIONALITY, TEMPLATES];
        let mut w = Walker::default();
        let (mut formulas, mut axioms, mut goals) = (0, 0, 0);
        let (mut axiom_clauses, mut negated, mut conjectures) = (TRUE, TRUE, None);
        let mut goal_vars = false;
        for s in statements.iter().filter(|s| !own.contains(&&*s.file)) {
            formulas += 1;
            // free variables are universal: existential once negated
            let conjecture = s.role == Role::Conjecture;
            let mut free = Vec::new();
            free_vars(&s.form, &mut Vec::new(), &mut free);
            w.free_universal = !conjecture;
            w.universal = !conjecture && !free.is_empty();
            let (pos, neg) = w.form(&s.form, if conjecture { Pol::Neg } else { Pol::Pos });
            match s.role {
                Role::Axiom => {
                    axioms += 1;
                    axiom_clauses = and(axiom_clauses, pos);
                }
                Role::NegatedConjecture => {
                    goals += 1;
                    negated = and(negated, pos);
                    goal_vars |= w.universal;
                }
                Role::Conjecture => {
                    goals += 1;
                    // the conjectures are proved together
                    conjectures = Some(conjectures.map_or(neg, |c| or(c, neg)));
                    goal_vars |= w.universal;
                }
            }
        }
        let goal_clauses = conjectures.map_or(negated, |c| and(negated, c));
        let count = |keep: fn(usize, bool) -> bool| w.symbols.iter().filter(|&&(_, n, f)| keep(n, f)).count();
        Features {
            higher_order,
            formulas,
            axioms,
            goals,
            axiom_clauses,
            goal_clauses,
            atoms: w.atoms,
            equalities: w.equalities,
            predicates: count(|_, f| !f),
            functions: count(|n, f| f && n > 0),
            constants: count(|n, f| f && n == 0),
            arity: w.arity,
            depth: w.depth,
            skolem: w.skolem,
            goal_vars,
        }
    }

    /// The class, as the module comment describes it.
    pub fn class(&self) -> String {
        let horn = |s: Shape| match (s.width, s.positive) {
            (0..=1, _) => 'U',
            (_, 0..=1) => 'H',
            _ => 'G',
        };
        let logic = if self.higher_order { 'H' } else { 'F' };
        let goals = if self.goals == 0 { 'N' } else { horn(self.goal_clauses) };
        let equality = match self.equalities {
            0 => 'N',
            n if n == self.atoms => 'P',
            _ => 'S',
        };
        let epr = if self.arity == 0 && !self.skolem { 'E' } else { 'F' };
        let ground = if self.goal_vars { 'N' } else { 'G' };
        let size = match self.atoms {
            0..100 => 'S',
            100..1000 => 'M',
            _ => 'L',
        };
        [logic, horn(self.axiom_clauses), goals, equality, epr, ground, size].iter().collect()
    }
}

impl fmt::Display for Features {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let all = and(self.axiom_clauses, self.goal_clauses);
        write!(
            f,
            "class {} formulas {} axioms {} goals {} clauses {} literals {} atoms {} equalities {} \
             predicates {} functions {} constants {} arity {} depth {}",
            self.class(),
            self.formulas,
            self.axioms,
            self.goals,
            all.clauses,
            all.lits,
            self.atoms,
            self.equalities,
            self.predicates,
            self.functions,
            self.constants,
            self.arity,
            self.depth
        )
    }
}

/// A walk over the formulas: counts, and what Skolemization would do.
#[derive(Default)]
struct Walker<'a> {
    /// Name, arity, and is it a function symbol?
    symbols: FxHashSet<(&'a str, usize, bool)>,
    atoms: u64,
    equalities: u64,
    arity: usize,
    depth: usize,
    skolem: bool,
    /// The statement has a quantifier of universal force: its clauses have
    /// variables.
    universal: bool,
    /// Are the free variables of the statement universal?
    free_universal: bool,
    /// The variables bound around the subformula, each with: is its
    /// quantifier of universal force?
    scope: Vec<(&'a str, bool)>,
    /// Inside the body of an epsilon term, which no clause has.
    in_term: bool,
}

impl<'a> Walker<'a> {
    /// The depth of `t`.
    fn term(&mut self, t: &'a PTerm) -> usize {
        match t {
            PTerm::Var(_) => 1,
            PTerm::App(f, args) => {
                self.symbols.insert((f, args.len(), true));
                self.arity = self.arity.max(args.len());
                1 + args.iter().map(|a| self.term(a)).max().unwrap_or(0)
            }
            PTerm::Eps(_, body) => {
                self.skolem = true;
                let (in_term, universal) = (self.in_term, self.universal);
                self.in_term = true;
                self.form(body, Pol::Both);
                (self.in_term, self.universal) = (in_term, universal);
                1
            }
        }
    }

    /// An atom with these arguments.
    fn atom(&mut self, args: impl IntoIterator<Item = &'a PTerm>) {
        self.atoms += 1;
        for a in args {
            let d = self.term(a);
            self.depth = self.depth.max(d);
        }
    }

    /// The clauses of `f` as written and negated, where it occurs with
    /// polarity `pol` in its statement.
    fn form(&mut self, f: &'a PForm, pol: Pol) -> (Shape, Shape) {
        const POS: Shape = Shape { clauses: 1, lits: 1, width: 1, positive: 1 };
        const NEG: Shape = Shape { clauses: 1, lits: 1, width: 1, positive: 0 };
        match f {
            PForm::True => (TRUE, FALSE),
            PForm::False => (FALSE, TRUE),
            PForm::Atom(p, args) => {
                self.symbols.insert((p, args.len(), false));
                self.atom(args);
                (POS, NEG)
            }
            PForm::Eq(a, b) => {
                self.equalities += 1;
                self.atom([a, b]);
                (POS, NEG)
            }
            PForm::Not(a) => {
                let (p, n) = self.form(a, pol.flip());
                (n, p)
            }
            PForm::And(xs) => xs.iter().fold((TRUE, FALSE), |(p, n), x| {
                let (xp, xn) = self.form(x, pol);
                (and(p, xp), or(n, xn))
            }),
            PForm::Or(xs) => xs.iter().fold((FALSE, TRUE), |(p, n), x| {
                let (xp, xn) = self.form(x, pol);
                (or(p, xp), and(n, xn))
            }),
            PForm::Imp(a, b) => {
                let (ap, an) = self.form(a, pol.flip());
                let (bp, bn) = self.form(b, pol);
                (or(an, bp), and(ap, bn))
            }
            PForm::Iff(a, b) => {
                let (ap, an) = self.form(a, Pol::Both);
                let (bp, bn) = self.form(b, Pol::Both);
                (and(or(an, bp), or(ap, bn)), and(or(ap, bp), or(an, bn)))
            }
            PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
                let forall = matches!(f, PForm::Forall(..));
                let universal = pol == Pol::Both || (pol == Pol::Pos) == forall;
                let existential = pol == Pol::Both || (pol == Pol::Pos) != forall;
                if existential && !self.skolem && !self.in_term {
                    // its Skolem functions take the free variables of
                    // universal force
                    let mut free = Vec::new();
                    free_vars(f, &mut Vec::new(), &mut free);
                    let of_universal = |v: &String| {
                        let bound = self.scope.iter().rev().find(|(w, _)| w == v);
                        bound.map_or(self.free_universal, |&(_, u)| u)
                    };
                    self.skolem = free.iter().any(of_universal);
                }
                if universal && !self.in_term {
                    self.universal |= !vs.is_empty();
                }
                let n = self.scope.len();
                self.scope.extend(vs.iter().map(|v| (v.as_str(), universal)));
                let shapes = self.form(b, pol);
                self.scope.truncate(n);
                shapes
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    fn features(example: &str) -> Features {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples").join(example);
        let (statements, sorts) = crate::problem::load(&file, None, false).ok().unwrap();
        Features::new(&statements, sorts.is_some())
    }

    #[test]
    fn classes_of_examples() {
        // Horn and non-Horn function-free clauses, a ground unit goal
        assert_eq!(features("epr.p").class(), "FGUNEGS");
        // unit equations with functions
        assert_eq!(features("group.p").class(), "FUUPFGS");
        // the negated conjecture has a variable; the Skolem term of Y is a
        // constant
        assert_eq!(features("drinker.p").class(), "FUUNENS");
        assert!(features("ho-choice.p").class().starts_with('H'));
        assert_eq!(features("features.p").class(), "FGUSFNS");
    }

    #[test]
    fn counts_of_an_example() {
        let f = features("features.p");
        let counts = (f.formulas, f.axioms, f.goals, f.atoms, f.equalities);
        assert_eq!(counts, (5, 4, 1, 7, 1));
        let symbols = (f.predicates, f.functions, f.constants, f.arity, f.depth);
        assert_eq!(symbols, (4, 0, 2, 0, 1));
        let all = and(f.axiom_clauses, f.goal_clauses);
        assert_eq!((all.clauses, all.lits), (7, 11));
    }

    #[test]
    fn clauses_by_distribution() {
        let a = |p: &str| PForm::Atom(p.into(), Vec::new());
        // (p & q) | (r & s) has 4 clauses of 2 literals; ~(p <=> q) has 2
        let dist = PForm::Or(vec![PForm::And(vec![a("p"), a("q")]), PForm::And(vec![a("r"), a("s")])]);
        let iff = PForm::Not(Box::new(PForm::Iff(Box::new(a("p")), Box::new(a("q")))));
        let mut w = Walker::default();
        let (pos, _) = w.form(&dist, Pol::Pos);
        assert_eq!(pos, Shape { clauses: 4, lits: 8, width: 2, positive: 2 });
        let (pos, neg) = w.form(&iff, Pol::Pos);
        assert_eq!(pos, Shape { clauses: 2, lits: 4, width: 2, positive: 2 });
        assert_eq!(neg.clauses, 2);
        // an existential under a universal makes a Skolem function
        let x = PTerm::Var("X".into());
        let y = PTerm::Var("Y".into());
        let body = PForm::Exists(vec!["Y".into()], Box::new(PForm::Atom("r".into(), vec![x, y])));
        let f = PForm::Forall(vec!["X".into()], Box::new(body));
        w.form(&f, Pol::Pos);
        assert!(w.skolem);
    }
}
