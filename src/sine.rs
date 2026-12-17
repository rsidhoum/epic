//! Axiom selection (SInE, after Hoder and Voronkov): the axioms that share
//! a rare symbol with the conjecture are relevant, then those that share a
//! rare symbol with these, and so on. A strategy with the setting `sine`
//! leaves the other inputs out. It may then miss a proof, but it claims
//! nothing more: a search that stops without a proof gives up.
//!
//! The symbols of a statement are its predicate and function symbols (not
//! equality, not variables). The generality of a symbol is the number of
//! axioms it occurs in. A symbol triggers an axiom when it occurs in it and
//! its generality is at most the tolerance times the least generality of
//! the symbols of the axiom, or at most the threshold. Starting from the
//! symbols of the conjecture, each round takes the axioms that the symbols
//! reached so far trigger, and reaches their symbols.
//!
//! A problem without conjecture has no goal to start from, unless the
//! setting `gtg` guesses one, as Vampire's `guess_the_goal` does: the last
//! formulas of the input, and those with a rare function symbol. The guess
//! changes no formula; it only says where the selection starts.

use crate::hol::{DEFINITIONS, EXTENSIONALITY, TEMPLATES};
use crate::raw::EPSILON_TYPES;
use crate::strategy::setting;
use crate::tptp::{EQUALITY_AXIOMS, PForm, PTerm, Role, Statement};
use rustc_hash::FxHashMap;

/// The level of a statement that the selection does not reach.
pub const UNREACHED: u32 = u32::MAX;

/// What the settings of a strategy say of its inputs: the selection, if
/// any, the guess of the goal, if any, and whether to leave out the unused
/// definitions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Selection {
    /// Leave out the axioms that the selection does not reach.
    pub sine: Option<Settings>,
    /// Without a conjecture, take some formulas for the goal.
    pub guess: Option<Guess>,
    /// Leave out the definitions of predicates used nowhere else (`updr`,
    /// see `unused`).
    pub unused: bool,
}

impl Selection {
    /// Reads a setting of the strategy string; false if it is not one of
    /// the selection.
    pub fn set(&mut self, s: &str) -> bool {
        let (mut sine, mut guess) = (self.sine.unwrap_or_default(), self.guess.unwrap_or_default());
        if s == "updr" {
            self.unused = true;
        } else if sine.set(s) {
            self.sine = Some(sine);
        } else if guess.set(s) {
            self.guess = Some(guess);
        } else {
            return false;
        }
        true
    }

    /// The settings that `set` reads to make this selection.
    pub fn settings(&self) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(s) = self.sine {
            let default = Settings::default();
            out.push(if s.tolerance == default.tolerance {
                "sine".to_string()
            } else {
                format!("sine{}", s.tolerance)
            });
            if s.depth != default.depth {
                out.push(format!("sd{}", s.depth));
            }
            if s.threshold != default.threshold {
                out.push(format!("sg{}", s.threshold));
            }
        }
        if let Some(g) = self.guess {
            if g.last > 0 {
                out.push(format!("gtgp{}", g.last));
            }
            if g.rare > 0 {
                out.push(format!("gtgs{}", g.rare));
            }
        }
        if self.unused {
            out.push("updr".to_string());
        }
        out
    }
}

/// How to guess the goal of a problem without conjecture: `gtg` (the last
/// formula, and those with a function symbol found in no other formula),
/// `gtgpN` (the last N formulas), `gtgsN` (the formulas with a function
/// symbol in at most N formulas). They combine.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Guess {
    /// The last this many formulas of the input are goals.
    pub last: u32,
    /// A formula with a function symbol (constants included) in at most
    /// this many formulas is a goal; 0: none.
    pub rare: u32,
}

impl Guess {
    /// Reads a setting of the strategy string; false if it is not a guess.
    pub fn set(&mut self, s: &str) -> bool {
        match setting(s) {
            ("gtg", None) => (self.last, self.rare) = (self.last.max(1), self.rare.max(1)),
            ("gtgp", None) => self.last = self.last.max(1),
            ("gtgp", Some(n)) if n > 0 => self.last = n,
            ("gtgs", None) => self.rare = self.rare.max(1),
            ("gtgs", Some(n)) if n > 0 => self.rare = n,
            _ => return false,
        }
        true
    }
}

/// The settings of the selection on the command line: `sine`, `sine15`,
/// `sd2`, `sg5`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// In tenths: a symbol triggers an axiom if its generality is at most
    /// this times the least generality of the symbols of the axiom.
    pub tolerance: u32,
    /// The most rounds; 0: no limit.
    pub depth: u32,
    /// A symbol in at most this many axioms triggers every one of them.
    pub threshold: u32,
}

impl Default for Settings {
    fn default() -> Self {
        Settings { tolerance: 10, depth: 0, threshold: 0 }
    }
}

impl Settings {
    /// Reads a setting of the strategy string; false if it is not one of
    /// the selection. A tolerance is at least 1 (`sine10`).
    pub fn set(&mut self, s: &str) -> bool {
        match setting(s) {
            ("sine", None) => {}
            ("sine", Some(n)) if n >= 10 => self.tolerance = n,
            ("sd", Some(n)) => self.depth = n,
            ("sg", Some(n)) => self.threshold = n,
            _ => return false,
        }
        true
    }
}

/// How a statement takes part in the selection.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// An axiom that εpic adds itself (equality, higher-order encoding),
    /// or the schema of an epsilon type of the input: always kept, as the
    /// problem needs it.
    Own,
    /// A conjecture or negated conjecture: where the selection starts.
    Goal,
    Axiom,
}

/// The symbols of the statements of a problem, as the selection needs
/// them.
#[derive(Clone, Default)]
pub struct Symbols {
    kinds: Vec<Kind>,
    /// Per statement, its symbols as numbers, each once.
    symbols: Vec<Vec<u32>>,
    /// Per symbol, the number of axioms it occurs in.
    generality: Vec<u32>,
    /// Per symbol, is it a function symbol (not a predicate)?
    function: Vec<bool>,
    /// Per statement, its place in the input (before `--shuffle`).
    place: Vec<usize>,
}

impl Symbols {
    pub fn new(statements: &[Statement]) -> Self {
        let mut me = Symbols::default();
        let mut ids = FxHashMap::default();
        for s in statements {
            let own = [EQUALITY_AXIOMS, DEFINITIONS, EXTENSIONALITY, TEMPLATES, EPSILON_TYPES];
            let kind = if own.contains(&&*s.file) {
                Kind::Own
            } else if matches!(s.role, Role::Conjecture | Role::NegatedConjecture) {
                Kind::Goal
            } else {
                Kind::Axiom
            };
            let mut symbols = Vec::new();
            if kind != Kind::Own {
                form(&s.form, &mut ids, &mut symbols);
                symbols.sort_unstable();
                symbols.dedup();
            }
            me.generality.resize(ids.len(), 0);
            if kind == Kind::Axiom {
                symbols.iter().for_each(|&x| me.generality[x as usize] += 1);
            }
            me.kinds.push(kind);
            me.symbols.push(symbols);
            me.place.push(s.written.as_ref().map_or(me.place.len(), |w| w.index));
        }
        me.function = vec![false; ids.len()];
        for (&(predicate, _, _), &x) in &ids {
            me.function[x as usize] = !predicate;
        }
        me
    }

    /// Per statement, is it a goal: a conjecture or a negated conjecture,
    /// or if there is none, a formula that `guess` takes for one.
    pub fn goals(&self, guess: Option<Guess>) -> Vec<bool> {
        let given: Vec<bool> = self.kinds.iter().map(|&k| k == Kind::Goal).collect();
        let Some(guess) = guess.filter(|_| !given.contains(&true)) else {
            return given;
        };
        // the formulas of the input in its order, without εpic's own axioms
        let mut axioms: Vec<usize> =
            (0..self.kinds.len()).filter(|&k| self.kinds[k] == Kind::Axiom).collect();
        axioms.sort_by_key(|&k| self.place[k]);
        let mut goal = given;
        for &k in axioms.iter().rev().take(guess.last as usize) {
            goal[k] = true;
        }
        let rare = |&x: &u32| self.function[x as usize] && self.generality[x as usize] <= guess.rare;
        for &k in &axioms {
            goal[k] |= self.symbols[k].iter().any(rare);
        }
        goal
    }

    /// The round at which the selection reaches each statement: 0 for the
    /// goals (see `goals`), for the axioms without symbols and for those of
    /// εpic, `UNREACHED` for the axioms it does not take. Without a goal
    /// there is nothing to select from: everything has level 0.
    pub fn levels(&self, settings: &Settings, guess: Option<Guess>) -> Vec<u32> {
        let n = self.kinds.len();
        let goal = self.goals(guess);
        if !goal.contains(&true) {
            return vec![0; n];
        }
        let mut level = vec![UNREACHED; n];
        // the axioms that each symbol triggers
        let mut triggers: Vec<Vec<u32>> = vec![Vec::new(); self.generality.len()];
        for (k, symbols) in self.symbols.iter().enumerate() {
            if self.kinds[k] != Kind::Axiom || goal[k] || symbols.is_empty() {
                level[k] = 0;
                continue;
            }
            let generality = |x: u32| self.generality[x as usize] as u64;
            let least = symbols.iter().map(|&x| generality(x)).min().unwrap_or(0);
            for &x in symbols {
                let g = generality(x);
                if 10 * g <= settings.tolerance as u64 * least || g <= settings.threshold as u64 {
                    triggers[x as usize].push(k as u32);
                }
            }
        }
        let mut reached = vec![false; self.generality.len()];
        let mut last: Vec<usize> = (0..n).filter(|&k| goal[k]).collect();
        let mut round = 0;
        while !last.is_empty() && (settings.depth == 0 || round < settings.depth) {
            round += 1;
            let mut next = Vec::new();
            for k in last {
                for &x in &self.symbols[k] {
                    if std::mem::replace(&mut reached[x as usize], true) {
                        continue;
                    }
                    for &a in &triggers[x as usize] {
                        if level[a as usize] == UNREACHED {
                            level[a as usize] = round;
                            next.push(a as usize);
                        }
                    }
                }
            }
            last = next;
        }
        level
    }
}

/// A symbol: predicate or function, name, arity.
type Key<'a> = (bool, &'a str, usize);

fn symbol<'a>(key: Key<'a>, ids: &mut FxHashMap<Key<'a>, u32>, out: &mut Vec<u32>) {
    let next = ids.len() as u32;
    out.push(*ids.entry(key).or_insert(next));
}

fn term<'a>(t: &'a PTerm, ids: &mut FxHashMap<Key<'a>, u32>, out: &mut Vec<u32>) {
    match t {
        PTerm::Var(_) => {}
        PTerm::App(f, args) => {
            symbol((false, f, args.len()), ids, out);
            args.iter().for_each(|a| term(a, ids, out));
        }
        PTerm::Eps(_, body) => form(body, ids, out),
    }
}

fn form<'a>(f: &'a PForm, ids: &mut FxHashMap<Key<'a>, u32>, out: &mut Vec<u32>) {
    match f {
        PForm::True | PForm::False => {}
        PForm::Atom(p, args) => {
            symbol((true, p, args.len()), ids, out);
            args.iter().for_each(|a| term(a, ids, out));
        }
        PForm::Eq(a, b) => {
            term(a, ids, out);
            term(b, ids, out);
        }
        PForm::Not(a) | PForm::Forall(_, a) | PForm::Exists(_, a) => form(a, ids, out),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| form(x, ids, out)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            form(a, ids, out);
            form(b, ids, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    /// `p(a, X)`: names in capitals are variables.
    fn atom(p: &str, args: &[&str]) -> PForm {
        let term = |a: &&str| {
            if a.starts_with(char::is_uppercase) {
                PTerm::Var(a.to_string())
            } else {
                PTerm::App(a.to_string(), Vec::new())
            }
        };
        PForm::Atom(p.into(), args.iter().map(term).collect())
    }

    fn rule(p: &str, q: &str) -> PForm {
        PForm::Imp(Box::new(atom(p, &["X"])), Box::new(atom(q, &["X"])))
    }

    fn statement(role: Role, form: PForm, file: &str) -> Statement {
        let (role_name, file) = (String::new(), Arc::from(file));
        Statement { name: String::new(), role, form, role_name, cnf: false, file, thf: None, written: None }
    }

    fn levels(forms: Vec<(Role, PForm)>, settings: Settings) -> Vec<u32> {
        let statements: Vec<_> = forms.into_iter().map(|(r, f)| statement(r, f, "p")).collect();
        Symbols::new(&statements).levels(&settings, None)
    }

    const U: u32 = UNREACHED;

    #[test]
    fn rounds_follow_the_rarest_symbols() {
        let chain = || {
            vec![
                (Role::Conjecture, atom("a3", &["k"])),
                (Role::Axiom, rule("a2", "a3")),
                (Role::Axiom, rule("a1", "a2")),
                (Role::Axiom, atom("a1", &["k"])),
                (Role::Axiom, atom("b", &["k"])),
            ]
        };
        // `b(k)` is triggered by `b` alone, which nothing reaches
        assert_eq!(levels(chain(), Settings::default()), [0, 1, 2, 1, U]);
        assert_eq!(levels(chain(), Settings { depth: 1, ..Settings::default() }), [0, 1, U, 1, U]);
        // without a conjecture nothing is selected
        let mut axioms = chain();
        axioms[0].0 = Role::Axiom;
        assert_eq!(levels(axioms, Settings::default()), [0; 5]);
    }

    #[test]
    fn tolerance_and_threshold_let_common_symbols_trigger() {
        // `mortal` and `socrates` are in three axioms each, `human` in two
        let socrates = || {
            vec![
                (Role::Conjecture, atom("mortal", &["socrates"])),
                (Role::Axiom, rule("human", "mortal")),
                (Role::Axiom, atom("human", &["socrates"])),
                (Role::Axiom, atom("mortal", &["fido"])),
                (Role::Axiom, atom("mortal", &["tom"])),
                (Role::Axiom, atom("greek", &["socrates"])),
                (Role::Axiom, atom("bald", &["socrates"])),
            ]
        };
        assert_eq!(levels(socrates(), Settings::default()), [0, U, U, U, U, U, U]);
        let tolerance = Settings { tolerance: 15, ..Settings::default() };
        assert_eq!(levels(socrates(), tolerance), [0, 1, 1, U, U, U, U]);
        let threshold = Settings { threshold: 3, ..Settings::default() };
        assert_eq!(levels(socrates(), threshold), [0, 1, 1, 1, 1, 1, 1]);
    }

    #[test]
    fn own_axioms_are_kept_and_not_counted() {
        let statements = [
            statement(Role::Conjecture, atom("p", &["c"]), "p"),
            statement(Role::Axiom, atom("r", &["c"]), "p"),
            // counted, it would make `c` more common than `r`
            statement(Role::Axiom, atom("s", &["c"]), EQUALITY_AXIOMS),
        ];
        assert_eq!(Symbols::new(&statements).levels(&Settings::default(), None), [0, 1, 0]);
    }

    #[test]
    fn a_guessed_goal_starts_the_selection() {
        let statements: Vec<_> = [
            rule("a1", "a2"),
            rule("a2", "a3"),
            atom("a1", &["k"]),
            // `c` occurs nowhere else
            atom("b", &["c"]),
            atom("a3", &["k"]),
        ]
        .into_iter()
        .map(|f| statement(Role::Axiom, f, "p"))
        .collect();
        let symbols = Symbols::new(&statements);
        let guess = |s: &str| {
            let mut g = Guess::default();
            assert!(g.set(s));
            Some(g)
        };
        let levels = |g| symbols.levels(&Settings::default(), g);
        assert_eq!(levels(None), [0; 5]);
        assert_eq!(levels(guess("gtgp")), [2, 1, 1, U, 0]);
        assert_eq!(levels(guess("gtgs")), [U, U, U, 0, U]);
        assert_eq!(levels(guess("gtg")), [2, 1, 1, 0, 0]);
        assert_eq!(symbols.goals(guess("gtgp2")), [false, false, false, true, true]);
        assert!(!Guess::default().set("gtgs0"));
        // a conjecture is the goal, whatever the guess
        let mut with_conjecture = statements.clone();
        with_conjecture[0].role = Role::Conjecture;
        let goals = Symbols::new(&with_conjecture).goals(guess("gtg"));
        assert_eq!(goals, [true, false, false, false, false]);
    }
}
