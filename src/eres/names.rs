//! Names for closed terms (`tgt`, `insN`): a closed term `t` is named by
//! the epsilon term `e = eps x. x = t`, made as a constant
//! (`Store::closed_name`), and rewritten to it.
//!
//! The critical formula of `e` at `t` is `(t = t) => (e = t)`. As a
//! clause, `t != t | e = t`, it is justified by its own pair, and it gives
//! the unit `t = e` by the lemmas of equality that any simplified clause
//! relies on. In the default order a constant is below every term that is
//! not one, so the unit is a rule that rewrites `t` to `e` everywhere.
//!
//! With `tgt` the terms are the closed subterms of the goal clauses: the
//! search then works on the goal's terms from the inside, as with the
//! definitions of Twee's goal transformation (Vampire's `tgt=ground`),
//! with epsilon terms in place of new constants. With `insN` they are the
//! closed sides of at least N symbols of the inequations of the input
//! clauses: `s != t | C` becomes `s != e | C`, and `t` is rewritten and
//! superposed into in its own unit `t = e`, apart from `C`, as with
//! Vampire's inequality splitting, which names `t` by a new predicate
//! instead (`p(s) | C` and `~p(t)`). A name is shared by every clause
//! with its term.
//!
//! The units are derived before the search and are the first input
//! clauses, the smallest term first, each with the terms named before it
//! replaced by their names: `g(f(a))` gives `f(a) = e1` and `g(e1) = e2`.
//! So they are rules, in normal form by each other, when the search
//! starts. The premises of a unit are the naming clauses of its term and
//! of the terms replaced in it.

use super::*;
use crate::order::term_gt;
use crate::rewrite::subterms;
use crate::store::{FNode, TermNode};

/// The most terms named in one problem: each name is one more rule.
const MAX_NAMES: usize = 64;

/// The names made so far: by term, its name and its naming clause.
type Names = FxHashMap<TermId, (TermId, u32)>;

/// Where a term to name comes from: is one of its clauses a goal clause,
/// and the least level of its clauses. Its unit has those marks.
type Marks = (bool, u32);

impl Eres {
    /// With `tgt` or `insN`, before the search: name the closed terms that
    /// they choose, neither constants nor epsilon terms, the smallest
    /// first, at most `MAX_NAMES`. With `tgt`, the closed subterms of the
    /// goal clauses; with `insN`, the closed sides of at least N symbols
    /// of the inequations of the input clauses, both sides if both are.
    /// A term that both choose is named once.
    pub(super) fn name_closed_terms(&mut self, st: &mut Store) {
        let (tgt, ins) = (self.opts.tgt, self.opts.ins);
        let mut marks: FxHashMap<TermId, Marks> = FxHashMap::default();
        let mut mark = |t: TermId, goal: bool, level: u32| {
            let m = marks.entry(t).or_insert((goal, level));
            *m = (m.0 || goal, m.1.min(level));
        };
        let mut terms = Vec::new();
        let mut seen = FxHashSet::default();
        for c in self.clauses.iter().filter(|c| !c.dead) {
            for &(a, sign) in c.lits.iter() {
                let x = &st.atoms[a as usize];
                // an atom that stands for a formula is never rewritten
                if tgt && c.goal && !self.defs.contains_key(&x.pred) {
                    x.args.iter().for_each(|&t| subterms(st, t, &mut terms, &mut seen));
                }
                if ins > 0 && !sign && Some(x.pred) == self.eq_pred() {
                    let heavy = |&&t: &&TermId| st.terms[t as usize].size >= ins;
                    x.args.iter().filter(heavy).for_each(|&t| mark(t, c.goal, c.level));
                }
            }
        }
        // the units of the terms of the goal are goal clauses
        terms.into_iter().for_each(|t| mark(t, true, 0));
        let mut terms: Vec<(TermId, Marks)> = marks.into_iter().collect();
        terms.retain(|&(t, _)| st.is_ground(t) && !st.args(t).is_empty() && st.eps_type(t).is_none());
        terms.sort_unstable_by_key(|&(t, _)| (st.terms[t as usize].size, t));
        terms.truncate(MAX_NAMES);
        self.name_terms(st, &terms);
    }

    /// Name each of the closed terms `terms`, which come before the terms
    /// they are part of: its naming clause, with the marks of the term,
    /// and from it the unit that rewrites the term to its name, first
    /// among the input clauses, in the order of `terms`. A term is left
    /// without a name when the order does not put it above its name (the
    /// unit would rewrite the name), or when its unit is not kept.
    fn name_terms(&mut self, st: &mut Store, terms: &[(TermId, Marks)]) {
        let Some(pred) = self.eq_pred() else { return };
        let mut names = Names::default();
        let before = self.inputs_left.len();
        self.preprocessing = true;
        for &(t, (goal, level)) in terms {
            let e = st.closed_name(pred, t);
            // the left side of the unit, and the naming clauses it rests on
            let mut used = Vec::new();
            let l = with_names(st, t, &names, &mut used, &mut FxHashMap::default());
            if !term_gt(st, l, e) {
                self.stats.unnamed += 1;
                continue;
            }
            let just = Some(Box::from([(e, t)]));
            let lits = naming_clause(st, e, t);
            let c = self.push(st, lits, 0, Origin::Input, Box::new([]), Box::new([]), just);
            self.mark_input(c, goal, level);
            // only a premise: the unit stands in its place
            self.kill(c);
            // the pairs of a premise go to the SAT check before the
            // clauses that use it
            if self.opts.satcheck > 0 {
                self.sat_pending.push((e, t));
            }
            let unit = st.atom(pred, vec![l, e]);
            let first = self.clauses.len();
            let pv = [c].iter().chain(&used).map(|&p| (p, Box::from([]))).collect();
            self.derive(st, vec![(unit, true)], pv, 0);
            if self.clauses.len() == first {
                self.stats.unnamed += 1;
                continue;
            }
            names.insert(t, (e, c));
            self.stats.named += 1;
        }
        self.preprocessing = false;
        // the units, derived last, go first
        self.inputs_left.rotate_left(before);
    }
}

/// The critical formula of the name `e` at the term `t` it names,
/// `(t = t) => (e = t)`, as a clause. Its atoms are read off the formula,
/// so that they are those of the refutation.
fn naming_clause(st: &mut Store, e: TermId, t: TermId) -> Vec<Lit> {
    let f = st.critical(e, t);
    let FNode::Imp(a, b) = st.forms[f as usize] else { unreachable!("a critical formula") };
    match (&st.forms[a as usize], &st.forms[b as usize]) {
        (&FNode::Atom(a), &FNode::Atom(b)) => vec![(a, false), (b, true)],
        _ => unreachable!("the body of a name is an equation"),
    }
}

/// `t` with each largest part that has a name replaced by it; `used` gets
/// the naming clauses of those parts.
fn with_names(
    st: &mut Store,
    t: TermId,
    names: &Names,
    used: &mut Vec<u32>,
    memo: &mut FxHashMap<TermId, TermId>,
) -> TermId {
    if let Some(&(e, c)) = names.get(&t) {
        if !used.contains(&c) {
            used.push(c);
        }
        return e;
    }
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let TermNode::App(f, args) = st.terms[t as usize].node.clone() else { return t };
    let new: Vec<TermId> = args.iter().map(|&a| with_names(st, a, names, used, memo)).collect();
    let r = if new[..] == args[..] { t } else { st.app(f, new) };
    memo.insert(t, r);
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::problem::Problem;
    use crate::refutation::{Config, Refutation};
    use crate::sine::Selection;
    use crate::tptp::{PForm, PTerm};
    use std::time::Duration;

    /// The goal `g(f(a)) != b` and the axiom `g(X) = b`.
    fn problem(st: &mut Store) -> Problem {
        let app = |f: &str, args: Vec<PTerm>| PTerm::App(f.into(), args);
        let gfa = app("g", vec![app("f", vec![app("a", vec![])])]);
        let goal = PForm::Not(Box::new(PForm::Eq(gfa, app("b", vec![]))));
        let axiom = PForm::Eq(app("g", vec![PTerm::Var("X".into())]), app("b", vec![]));
        Problem::of_clauses(st, vec![goal, axiom])
    }

    /// The terms `f(a)` and `g(f(a))`.
    fn terms(st: &mut Store) -> [TermId; 2] {
        let [a, f, g] = [("a", 0), ("f", 1), ("g", 1)].map(|(s, n)| st.find_sym(s, n, false).unwrap());
        let a = st.app(a, vec![]);
        let fa = st.app(f, vec![a]);
        [fa, st.app(g, vec![fa])]
    }

    const CONFIG: Config =
        Config { deadline: None, certify: false, minimize: false, trace: false, cax: false };

    /// The search on `problem` with the options `opts`, before it names
    /// any term, the first clause that starts with a negative literal
    /// marked as the goal.
    fn search(r: &mut Refutation, problem: &Problem, opts: Options) -> Eres {
        let lifted = problem.lift(r.st).unwrap();
        let using = problem.using(r.st, false, false, false, Selection::default());
        let unnamed = Options { tgt: false, ins: 0, ..opts };
        let mut eres = Eres::new(r.st, &lifted, r.bot, unnamed, &using, None);
        let goal = eres.clauses.iter().position(|c| !c.lits[0].1).unwrap();
        eres.clauses[goal].goal = true;
        eres.opts = opts;
        eres
    }

    #[test]
    fn the_terms_of_the_goal_are_named_from_the_inside() {
        let mut st = Store::new();
        let problem = problem(&mut st);
        let mut r = Refutation::new(&mut st, &problem, &CONFIG);
        r.add_inputs();
        let mut eres = search(&mut r, &problem, Options { tgt: true, ..Options::default() });
        let inputs = eres.inputs_left.clone();
        eres.name_closed_terms(r.st);
        assert_eq!((eres.stats.named, eres.stats.unnamed), (2, 0));
        let st = &mut *r.st;
        let [fa, gfa] = terms(st);
        let eq = eres.eq_pred().unwrap();
        let (e1, e2) = (st.closed_name(eq, fa), st.closed_name(eq, gfa));
        // the units f(a) = e1 and g(e1) = e2 first, then the input clauses
        let [u1, u2] = [eres.inputs_left[0], eres.inputs_left[1]];
        assert!(eres.inputs_left.iter().skip(2).eq(inputs.iter()));
        let ge1 = st.app(st.find_sym("g", 1, false).unwrap(), vec![e1]);
        let units = [st.atom(eq, vec![fa, e1]), st.atom(eq, vec![ge1, e2])];
        assert_eq!(eres.clauses[u1 as usize].lits[..], [(units[0], true)]);
        assert_eq!(eres.clauses[u2 as usize].lits[..], [(units[1], true)]);
        assert!(eres.clauses[u1 as usize].goal && eres.clauses[u2 as usize].goal);
        // the second from the naming clauses of g(f(a)) and of f(a): each
        // is the critical formula of its name, with its pair
        let Origin::Derived { prem } = &eres.clauses[u2 as usize].origin else { panic!("not derived") };
        let naming: Vec<u32> = prem.iter().map(|p| p.0).collect();
        assert_eq!(naming.len(), 2);
        for (c, e, t) in [(naming[0], e2, gfa), (naming[1], e1, fa)] {
            let x = &eres.clauses[c as usize];
            let lits = [(st.atom(eq, vec![t, t]), false), (st.atom(eq, vec![e, t]), true)];
            assert_eq!(x.lits[..], lits);
            assert_eq!(x.just.as_deref(), Some(&[(e, t)][..]));
            assert!(x.dead && matches!(x.origin, Origin::Input));
            assert_eq!(clause_form_of(st, &lits), st.critical(e, t));
        }
        // the refutation has the critical formulas of the names
        let later = Instant::now() + Duration::from_secs(60);
        let Status::Refuted(pairs, lemmas) = eres.saturate(r.st, later) else { panic!("not refuted") };
        assert!(pairs.contains(&(e1, fa)) && pairs.contains(&(e2, gfa)));
        pairs.into_iter().for_each(|p| drop(r.add(p)));
        lemmas.into_iter().for_each(|l| r.add_lemma(l));
        assert_eq!(r.solve(), Some(false));
    }

    /// `~a | b` as the implication `a => b`.
    fn clause_form_of(st: &mut Store, lits: &[Lit; 2]) -> crate::store::FId {
        let (a, b) = (st.f_atom(lits[0].0), st.f_atom(lits[1].0));
        st.f_imp(a, b)
    }

    /// With `insN`, the closed sides of at least N symbols of the
    /// inequations are named, whole, in every clause; the unit of a side
    /// is a goal clause if a clause with that side is one.
    #[test]
    fn the_heavy_sides_of_inequations_are_named() {
        let mut st = Store::new();
        // the goal g(f(a)) != b, and f(f(b)) != g(g(b)) | g(X) = b
        let app = |f: &str, args: Vec<PTerm>| PTerm::App(f.into(), args);
        let twice = |f: &str, g: &str, c: &str| app(f, vec![app(g, vec![app(c, vec![])])]);
        let b = || app("b", vec![]);
        let goal = PForm::Not(Box::new(PForm::Eq(twice("g", "f", "a"), b())));
        let sides = PForm::Not(Box::new(PForm::Eq(twice("f", "f", "b"), twice("g", "g", "b"))));
        let axiom = PForm::Or(vec![sides, PForm::Eq(app("g", vec![PTerm::Var("X".into())]), b())]);
        let problem = Problem::of_clauses(&mut st, vec![goal, axiom]);
        let mut r = Refutation::new(&mut st, &problem, &CONFIG);
        let twice = |st: &mut Store, f: &str, g: &str, c: &str| {
            let [f, g] = [f, g].map(|s| st.find_sym(s, 1, false).unwrap());
            let c = st.app(st.find_sym(c, 0, false).unwrap(), vec![]);
            let gc = st.app(g, vec![c]);
            st.app(f, vec![gc])
        };
        let [gfa, ffb, ggb] =
            [("g", "f", "a"), ("f", "f", "b"), ("g", "g", "b")].map(|(f, g, c)| twice(r.st, f, g, c));

        // the three sides of 3 symbols, first among the inputs: each unit
        // is its side, whole, and its name
        let mut eres = search(&mut r, &problem, Options { ins: 3, ..Options::default() });
        let inputs = eres.inputs_left.clone();
        eres.name_closed_terms(r.st);
        assert_eq!((eres.stats.named, eres.stats.unnamed), (3, 0));
        assert!(eres.inputs_left.iter().skip(3).eq(inputs.iter()));
        let eq = eres.eq_pred().unwrap();
        let units: Vec<&Clause> =
            eres.inputs_left.iter().take(3).map(|&c| &eres.clauses[c as usize]).collect();
        for (t, goal) in [(gfa, true), (ffb, false), (ggb, false)] {
            let e = r.st.closed_name(eq, t);
            let lits = [(r.st.atom(eq, vec![t, e]), true)];
            let unit = units.iter().find(|c| c.lits[..] == lits).expect("no unit");
            assert_eq!(unit.goal, goal);
        }

        // no side has 4 symbols
        let mut eres = search(&mut r, &problem, Options { ins: 4, ..Options::default() });
        eres.name_closed_terms(r.st);
        assert_eq!((eres.stats.named, eres.stats.unnamed), (0, 0));
        assert_eq!(eres.inputs_left, inputs);

        // with `tgt`, f(a) too, and g(f(a)) once
        let mut eres = search(&mut r, &problem, Options { tgt: true, ins: 3, ..Options::default() });
        eres.name_closed_terms(r.st);
        assert_eq!((eres.stats.named, eres.stats.unnamed), (4, 0));
        assert!(eres.inputs_left.iter().skip(4).eq(inputs.iter()));
    }

    /// No name for a term that the order does not put above it (the
    /// lexicographic path order with the epsilon symbols first), nor for
    /// one whose unit is too heavy to keep.
    #[test]
    fn a_term_not_above_its_name_is_left_without() {
        let mut st = Store::new();
        let problem = problem(&mut st);
        let mut r = Refutation::new(&mut st, &problem, &CONFIG);
        let tgt = Options { tgt: true, ..Options::default() };
        let mut eres = search(&mut r, &problem, Options { max_weight: 3, ..tgt });
        let inputs = eres.inputs_left.clone();
        eres.name_closed_terms(r.st);
        assert_eq!((eres.stats.named, eres.stats.unnamed), (0, 2));
        assert_eq!(eres.inputs_left, inputs);
        let using = problem.using(r.st, false, false, false, Selection::default());
        let mut order = crate::order::Settings::default();
        assert!(order.set("lpo") && order.set("prec=arity+eps"));
        order.apply(r.st, &problem, &using, true);
        let mut eres = search(&mut r, &problem, tgt);
        eres.name_closed_terms(r.st);
        assert_eq!((eres.stats.named, eres.stats.unnamed), (0, 2));
        assert_eq!(eres.inputs_left, inputs);
    }
}
