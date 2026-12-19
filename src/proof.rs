//! A proof in TSTP: a derivation from the problem's formulas to `$false`.
//!
//! - The leaves are the problem's formulas, cited from their files; the
//!   conjecture is negated (`cth`).
//! - Each epsilon symbol `epsK` that a step relies on gets its choice axiom
//!   `! [X1..Xn] : ((? [X0] : A) => A[X0 := epsK(X1..Xn)])`, the
//!   Skolemization (`esa`) of the tautology
//!   `! [X1..Xn] : ? [Y] : ((? [X0] : A) => A[X0 := Y])`.
//! - Large terms are named by definitions `tN(..) = term`, since epsilon
//!   terms nest and their trees can be exponentially larger than their
//!   graphs.
//! - Each input formula used is translated into its quantifier-free epsilon
//!   form (`thm`, from the formula and the choice axioms of its quantifiers
//!   of existential force: a quantifier of universal force instantiates).
//! - Each critical instance `A(t) => A(epsK(..))` used follows from the
//!   choice axiom of `epsK` (`thm`).
//! - Each equality lemma used, a ground clause, is valid in logic with
//!   equality: a leaf of the theory of equality, or a step from the
//!   definitions of the terms it names.
//! - A translation (but that of a conjecture) or a critical instance that
//!   is valid in itself is printed as such a lemma, without the parents it
//!   does not need, or as a leaf `introduced(tautology,[],[])` if it is
//!   valid in propositional logic. So are the instances of the axioms of
//!   equality that εpic adds when equality is a predicate, and their
//!   critical instances: the axioms are not in the proof.
//! - `$false` follows propositionally from those formulas (`thm`; the
//!   refutation is checked by reverse unit propagation).
//!
//! A step lists as parents only the formulas that it uses. A name is a
//! constant like any other: the step that only mentions it holds whatever
//! the name stands for, and does not list its definition. The step lists
//! the definition when it reads the term behind the name: when an instance
//! of a parent has the term written out where the step has its name, or
//! the other way round, or when an equality lemma holds by congruence only
//! with the term. A name that no step reads has no definition in the
//! proof.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::clausify::{InputClause, Lit};
use crate::model::Structure;
use crate::problem::Problem;
use crate::refutation::Proof;
use crate::store::{FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use crate::tptp::{self, PForm, PTerm, Role, Statement, free_vars};
use crate::translate::Input;

/// The cost of a definition record beyond its two sides, in symbols (about
/// 70 characters; from 2 to 32 the proofs of LCL403+2 and LCL017-1 change
/// by 5% at most, and 16 gives the smallest).
const DEF_COST: u64 = 16;

/// The most branches into which `Printer::valid` splits the denial of a
/// formula, and the most literals in them: the formulas it is meant for,
/// instances of the axioms of equality and their critical formulas, are
/// small.
const MAX_BRANCHES: usize = 64;
const MAX_LITERALS: usize = 1024;
/// The most times that `Printer::valid` splits a subformula of one
/// formula: an equivalence is split twice, so nested equivalences would
/// otherwise take a time exponential in their depth.
const MAX_SPLITS: usize = 4096;

/// What a printed formula mentions: named terms and epsilon symbols.
#[derive(Default, Clone)]
struct Uses {
    defs: Vec<usize>,
    types: Vec<u32>,
}

/// A named term: `name(vars) = rhs`.
struct Def {
    vars: Vec<u32>,
    rhs: String,
    uses: Uses,
    rec: Option<usize>,
}

/// The walk of the body of an epsilon type beside one side of a critical
/// formula of the type (`Printer::instance_form`).
#[derive(Default)]
struct Match {
    /// The named terms whose definitions the side needs.
    need: FxHashSet<usize>,
    /// On the side of the epsilon term, that term: the choice axiom writes
    /// it `epsK(X1,..,Xn)` in place of `X0`. On the side of the witness,
    /// `X0` is the variable of the existential quantifier.
    eps: Option<TermId>,
    terms: FxHashSet<(TermId, TermId)>,
    forms: FxHashSet<(FId, FId)>,
}

/// The walk of a formula of the problem beside its translation
/// (`Printer::source_form`).
#[derive(Default)]
struct Translation {
    /// The named terms whose definitions the translation needs.
    need: FxHashSet<usize>,
    /// The epsilon types of the quantifiers of existential force whose
    /// variables occur.
    types: FxHashSet<u32>,
    /// Has the formula epsilon terms of its own?
    written: bool,
}

/// A congruence closure on the terms of literals as a proof prints them
/// (`Printer::contradictory`).
#[derive(Default)]
struct Printed {
    index: FxHashMap<TermId, usize>,
    /// The applications: node, symbol, arguments.
    apps: Vec<(usize, SymId, Vec<usize>)>,
    parent: Vec<usize>,
}

impl Printed {
    fn find(&mut self, mut i: usize) -> usize {
        while self.parent[i] != i {
            self.parent[i] = self.parent[self.parent[i]];
            i = self.parent[i];
        }
        i
    }

    fn union(&mut self, i: usize, j: usize) {
        let (a, b) = (self.find(i), self.find(j));
        self.parent[a] = b;
    }

    /// Congruence to a fixpoint.
    fn close(&mut self) {
        let apps = std::mem::take(&mut self.apps);
        loop {
            let mut sigs: FxHashMap<(SymId, Vec<usize>), usize> = FxHashMap::default();
            let mut changed = false;
            for (i, f, args) in &apps {
                let sig = (*f, args.iter().map(|&a| self.find(a)).collect());
                let first = *sigs.entry(sig).or_insert(*i);
                if self.find(*i) != self.find(first) {
                    self.union(*i, first);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        self.apps = apps;
    }
}

/// Has a quantifier existential force, at this polarity (1 asserted, -1
/// denied, 0 both)? As `crate::translate` decides it.
fn existential(exists: bool, pol: i8) -> bool {
    pol == 0 || exists == (pol > 0)
}

enum Source {
    /// A complete source: `file(..)` or `introduced(..)`.
    Fixed(String),
    /// `inference(rule, [info], [parents])`.
    Inference(&'static str, String),
}

/// An annotated formula.
struct Rec {
    lang: &'static str,
    /// Leaves keep their name; the others are numbered in output order.
    name: Option<String>,
    role: &'static str,
    formula: String,
    source: Source,
    parents: Vec<usize>,
    /// For the order of the output: the symbols it mentions are introduced
    /// before it.
    uses: Uses,
}

struct Printer<'a> {
    st: &'a Store,
    eps: String,
    tdef: String,
    /// The terms to name (see `plan_names`).
    named: FxHashSet<TermId>,
    names: FxHashMap<TermId, usize>,
    defs: Vec<Def>,
    recs: Vec<Rec>,
    choice: FxHashMap<u32, usize>,
    leaves: FxHashMap<usize, usize>,
    /// The translations of the leaves of a higher-order problem.
    first_order: FxHashMap<usize, usize>,
    /// Print the formulas valid in themselves as leaves (`valid`).
    valid_leaves: bool,
}

/// Is the formula ground and quantifier-free? Then it is its own
/// translation.
fn ground_qf(f: &PForm) -> bool {
    fn term(t: &PTerm) -> bool {
        match t {
            PTerm::Var(_) | PTerm::Eps(..) => false,
            PTerm::App(_, args) => args.iter().all(term),
        }
    }
    match f {
        PForm::True | PForm::False => true,
        PForm::Atom(_, args) => args.iter().all(term),
        PForm::Eq(a, b) => term(a) && term(b),
        PForm::Not(a) => ground_qf(a),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().all(ground_qf),
        PForm::Imp(a, b) | PForm::Iff(a, b) => ground_qf(a) && ground_qf(b),
        PForm::Forall(..) | PForm::Exists(..) => false,
    }
}

/// A prefix `p` such that no name in `taken` is `p` followed by digits.
fn fresh_prefix(cands: &[&str], taken: &FxHashSet<&str>) -> String {
    let clash = |p: &str| {
        taken.iter().any(|n| {
            n.len() > p.len() && n.starts_with(p) && n[p.len()..].bytes().all(|b| b.is_ascii_digit())
        })
    };
    let mut p =
        cands.iter().find(|p| !clash(p)).map(|p| p.to_string()).unwrap_or_else(|| cands[0].to_string());
    while clash(&p) {
        p.push('_');
    }
    p
}

impl<'a> Printer<'a> {
    fn sym(&self, f: SymId) -> String {
        match self.st.syms[f as usize].kind {
            SymKind::Eps(k) => format!("{}{}", self.eps, k),
            _ => self.st.syms[f as usize].name.clone(),
        }
    }

    /// Which terms to name, for the formulas `roots`, each printed as many
    /// times as it says. A term is named when the copies that its name
    /// saves outweigh its definition: when `(n - 1) * (s - a) > a + v + c`,
    /// where `n` is the number of times it would be printed (each time a
    /// formula or an unnamed term that contains it is), `s` its printed
    /// size (its named subterms counting as their names applied to their
    /// variables), `v` its number of variables, `a = v + 1` the size of its
    /// name applied to them, and `c` the cost of a definition record. Both
    /// `n` and `s` depend on what else is named: decided from the root
    /// terms down, with the sizes of the previous round (the trees, at
    /// first), three times.
    fn plan_names(&mut self, roots: &[(FId, u64)]) {
        let st = self.st;
        // the formulas, each with the number of times it is printed
        let mut fmult: FxHashMap<FId, u64> = FxHashMap::default();
        let mut todo: Vec<FId> = Vec::new();
        for &(f, m) in roots {
            let e = fmult.entry(f).or_insert(0);
            if *e == 0 {
                todo.push(f);
            }
            *e = e.saturating_add(m);
        }
        let mut fs: Vec<FId> = Vec::new();
        let mut fseen: FxHashSet<FId> = todo.iter().copied().collect();
        while let Some(f) = todo.pop() {
            fs.push(f);
            let kids: Vec<FId> = match &st.forms[f as usize] {
                FNode::Not(a) => vec![*a],
                FNode::And(xs) | FNode::Or(xs) => xs.to_vec(),
                FNode::Imp(a, b) | FNode::Iff(a, b) => vec![*a, *b],
                _ => Vec::new(),
            };
            for k in kids {
                if fseen.insert(k) {
                    todo.push(k);
                }
            }
        }
        // subformulas have smaller ids: from the top down
        fs.sort_unstable_by(|a, b| b.cmp(a));
        let mut top: FxHashMap<TermId, u64> = FxHashMap::default();
        for &f in &fs {
            let m = fmult.get(&f).copied().unwrap_or(0);
            match &st.forms[f as usize] {
                FNode::Atom(a) => {
                    for &t in st.atoms[*a as usize].args.iter() {
                        let e = top.entry(t).or_insert(0);
                        *e = e.saturating_add(m);
                    }
                }
                FNode::Not(a) => {
                    let e = fmult.entry(*a).or_insert(0);
                    *e = e.saturating_add(m);
                }
                FNode::And(xs) | FNode::Or(xs) => {
                    for &x in xs.iter() {
                        let e = fmult.entry(x).or_insert(0);
                        *e = e.saturating_add(m);
                    }
                }
                FNode::Imp(a, b) | FNode::Iff(a, b) => {
                    for x in [*a, *b] {
                        let e = fmult.entry(x).or_insert(0);
                        *e = e.saturating_add(m);
                    }
                }
                FNode::True | FNode::False => {}
            }
        }
        // the terms, subterms first (they have smaller ids)
        let mut ts: Vec<TermId> = Vec::new();
        let mut tseen: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = top.keys().copied().collect();
        while let Some(t) = stack.pop() {
            if tseen.insert(t) {
                ts.push(t);
                stack.extend(st.args(t).iter().copied());
            }
        }
        ts.sort_unstable();
        let index: FxHashMap<TermId, usize> = ts.iter().enumerate().map(|(i, &t)| (t, i)).collect();
        // variables, and the sizes of the trees
        let mut nvars: Vec<u64> = vec![0; ts.len()];
        let mut size: Vec<u64> = vec![1; ts.len()];
        let mut vsets: Vec<Vec<u32>> = vec![Vec::new(); ts.len()];
        for (i, &t) in ts.iter().enumerate() {
            match &st.terms[t as usize].node {
                TermNode::Var(v) => vsets[i] = vec![*v],
                TermNode::App(_, args) => {
                    let mut vs: Vec<u32> = Vec::new();
                    for &a in args.iter() {
                        let j = index[&a];
                        size[i] = size[i].saturating_add(size[j]);
                        if !st.terms[a as usize].ground {
                            vs.extend_from_slice(&vsets[j]);
                        }
                    }
                    vs.sort_unstable();
                    vs.dedup();
                    vsets[i] = vs;
                }
            }
            nvars[i] = vsets[i].len() as u64;
        }
        drop(vsets);
        let mut named = vec![false; ts.len()];
        for _round in 0..3 {
            // from the top down: how often each would be printed
            let mut occ: Vec<u64> = ts.iter().map(|t| top.get(t).copied().unwrap_or(0)).collect();
            let mut next = vec![false; ts.len()];
            for i in (0..ts.len()).rev() {
                let t = ts[i];
                let TermNode::App(_, args) = &st.terms[t as usize].node else { continue };
                let (n, a, v) = (occ[i], nvars[i] + 1, nvars[i]);
                next[i] = n >= 2 && size[i] > a && (n - 1).saturating_mul(size[i] - a) > a + v + DEF_COST;
                let m = if next[i] { 1 } else { n };
                for &x in args.iter() {
                    let j = index[&x];
                    occ[j] = occ[j].saturating_add(m);
                }
            }
            named = next;
            // from the bottom up: the printed sizes
            for (i, &t) in ts.iter().enumerate() {
                if let TermNode::App(_, args) = &st.terms[t as usize].node {
                    let mut n = 1u64;
                    for &x in args.iter() {
                        let j = index[&x];
                        n = n.saturating_add(if named[j] { nvars[j] + 1 } else { size[j] });
                    }
                    size[i] = n;
                }
            }
        }
        self.named = ts.iter().zip(named.iter()).filter(|p| *p.1).map(|p| *p.0).collect();
    }

    fn vars_of(&self, t: TermId, seen: &mut FxHashSet<TermId>, out: &mut Vec<u32>) {
        if self.st.terms[t as usize].ground || !seen.insert(t) {
            return;
        }
        match &self.st.terms[t as usize].node {
            TermNode::Var(v) => out.push(*v),
            TermNode::App(_, args) => args.iter().for_each(|&a| self.vars_of(a, seen, out)),
        }
    }

    /// `f(args)`, the arguments printed by `arg`.
    fn app(&self, f: SymId, args: Vec<String>) -> String {
        let name = self.sym(f);
        if args.is_empty() { name } else { format!("{}({})", name, args.join(",")) }
    }

    /// The name of a large term (defined on first use).
    fn def_of(&mut self, t: TermId) -> Option<usize> {
        if let Some(&d) = self.names.get(&t) {
            return Some(d);
        }
        if !self.named.contains(&t) {
            return None;
        }
        let st = self.st;
        let TermNode::App(f, args) = &st.terms[t as usize].node else { return None };
        let mut uses = Uses::default();
        if let Some(k) = st.eps_type_of_sym(*f) {
            uses.types.push(k);
        }
        let a: Vec<String> = args.iter().map(|&x| self.term(x, None, &mut uses)).collect();
        let rhs = self.app(*f, a);
        let mut vars = Vec::new();
        self.vars_of(t, &mut FxHashSet::default(), &mut vars);
        vars.sort_unstable();
        vars.dedup();
        let d = self.defs.len();
        self.defs.push(Def { vars, rhs, uses, rec: None });
        self.names.insert(t, d);
        Some(d)
    }

    /// A term, where `X0` stands for `x0` if given.
    fn term(&mut self, t: TermId, x0: Option<&str>, u: &mut Uses) -> String {
        let st = self.st;
        match &st.terms[t as usize].node {
            TermNode::Var(v) => match x0 {
                Some(s) if *v == 0 => s.to_string(),
                _ => format!("X{}", v),
            },
            TermNode::App(f, args) => {
                if let Some(d) = self.def_of(t) {
                    u.defs.push(d);
                    let vars = self.defs[d].vars.clone();
                    let a: Vec<String> = vars
                        .iter()
                        .map(|&v| match x0 {
                            Some(s) if v == 0 => s.to_string(),
                            _ => format!("X{}", v),
                        })
                        .collect();
                    let name = format!("{}{}", self.tdef, d);
                    return if a.is_empty() { name } else { format!("{}({})", name, a.join(",")) };
                }
                if let Some(k) = st.eps_type_of_sym(*f) {
                    u.types.push(k);
                }
                let a: Vec<String> = args.iter().map(|&x| self.term(x, x0, u)).collect();
                self.app(*f, a)
            }
        }
    }

    fn form(&mut self, f: FId, x0: Option<&str>, u: &mut Uses) -> String {
        let st = self.st;
        match &st.forms[f as usize] {
            FNode::True => "$true".into(),
            FNode::False => "$false".into(),
            FNode::Atom(a) => {
                let info = &st.atoms[*a as usize];
                let args: Vec<String> = info.args.iter().map(|&t| self.term(t, x0, u)).collect();
                if st.syms[info.pred as usize].name == "=" && args.len() == 2 {
                    return format!("({} = {})", args[0], args[1]);
                }
                self.app(info.pred, args)
            }
            FNode::Not(a) => format!("~ {}", self.form(*a, x0, u)),
            FNode::And(xs) | FNode::Or(xs) => {
                let (op, unit) = if matches!(st.forms[f as usize], FNode::And(_)) {
                    (" & ", "$true")
                } else {
                    (" | ", "$false")
                };
                if xs.is_empty() {
                    return unit.into();
                }
                let v: Vec<String> = xs.iter().map(|&x| self.form(x, x0, u)).collect();
                format!("({})", v.join(op))
            }
            FNode::Imp(a, b) => format!("({} => {})", self.form(*a, x0, u), self.form(*b, x0, u)),
            FNode::Iff(a, b) => format!("({} <=> {})", self.form(*a, x0, u), self.form(*b, x0, u)),
        }
    }

    fn add(&mut self, r: Rec) -> usize {
        self.recs.push(r);
        self.recs.len() - 1
    }

    fn leaf(&mut self, stmts: &[Statement], i: usize) -> usize {
        if let Some(&r) = self.first_order.get(&i).or(self.leaves.get(&i)) {
            return r;
        }
        let s = &stmts[i];
        let (lang, formula, source) = tptp::leaf(s);
        let role = match s.role_name.as_str() {
            "axiom" => "axiom",
            "hypothesis" => "hypothesis",
            "definition" => "definition",
            "assumption" => "assumption",
            "lemma" => "lemma",
            "theorem" => "theorem",
            "corollary" => "corollary",
            "conjecture" => "conjecture",
            "question" => "question",
            "negated_conjecture" => "negated_conjecture",
            _ => "plain",
        };
        let mut r = self.add(Rec {
            lang: if s.thf.is_some() { "thf" } else { lang },
            name: Some(s.name.clone()),
            role,
            formula: s.thf.as_ref().map_or(formula.clone(), |t| t.to_string()),
            source: Source::Fixed(source),
            parents: Vec::new(),
            uses: Uses::default(),
        });
        self.leaves.insert(i, r);
        if s.thf.is_some() {
            r = self.add(Rec {
                lang,
                name: None,
                role: if s.role == Role::Conjecture { "conjecture" } else { "plain" },
                formula,
                source: Source::Inference("higher_order_translation", "status(thm)".into()),
                parents: vec![r],
                uses: Uses::default(),
            });
            self.first_order.insert(i, r);
        }
        r
    }

    /// The choice axiom of type `k`, after the tautology it Skolemizes.
    fn choice_axiom(&mut self, k: u32) -> usize {
        if let Some(&r) = self.choice.get(&k) {
            return r;
        }
        let ty = self.st.types[k as usize].clone();
        let params: Vec<String> = (1..=ty.nparams).map(|i| format!("X{}", i)).collect();
        let name = format!("{}{}", self.eps, k);
        let head = if params.is_empty() { name.clone() } else { format!("{}({})", name, params.join(",")) };
        let all = if params.is_empty() { String::new() } else { format!("! [{}] : ", params.join(",")) };
        let mut u = Uses::default();
        let body = self.form(ty.body, None, &mut u);
        let at_y = self.form(ty.body, Some("Y"), &mut u);
        let at_e = self.form(ty.body, Some(&head), &mut u);
        let taut = self.add(Rec {
            lang: "fof",
            name: None,
            role: "plain",
            formula: format!("{}? [Y] : ((? [X0] : {}) => {})", all, body, at_y),
            source: Source::Fixed("introduced(tautology,[],[])".into()),
            parents: Vec::new(),
            uses: u.clone(),
        });
        let r = self.add(Rec {
            lang: "fof",
            name: None,
            role: "plain",
            formula: format!("{}((? [X0] : {}) => {})", all, body, at_e),
            source: Source::Inference(
                "skolemize",
                format!("status(esa),new_symbols(skolem,[{}]),skolemize(Y,{})", name, head),
            ),
            parents: vec![taut],
            uses: u,
        });
        self.choice.insert(k, r);
        r
    }

    /// The named terms `ds` and those that their definitions name, sorted.
    fn closure(&self, ds: &[usize]) -> Vec<usize> {
        let mut seen = FxHashSet::default();
        let mut todo: Vec<usize> = ds.to_vec();
        let mut all = Vec::new();
        while let Some(d) = todo.pop() {
            if seen.insert(d) {
                all.push(d);
                todo.extend(self.defs[d].uses.defs.iter().copied());
            }
        }
        all.sort_unstable();
        all
    }

    /// The definition record of the named term `d`.
    fn def_rec(&mut self, d: usize) -> usize {
        if let Some(r) = self.defs[d].rec {
            return r;
        }
        let name = format!("{}{}", self.tdef, d);
        let def = &self.defs[d];
        let vars: Vec<String> = def.vars.iter().map(|v| format!("X{}", v)).collect();
        let formula = if vars.is_empty() {
            format!("{} = {}", name, def.rhs)
        } else {
            format!("! [{}] : {}({}) = {}", vars.join(","), name, vars.join(","), def.rhs)
        };
        let uses = def.uses.clone();
        let r = self.add(Rec {
            lang: "fof",
            name: None,
            role: "definition",
            formula,
            source: Source::Fixed(format!("introduced(definition,[new_symbols(definition,[{}])],[])", name)),
            parents: Vec::new(),
            uses,
        });
        self.defs[d].rec = Some(r);
        r
    }

    /// The named terms that the walk meets in a term, but not those inside
    /// their definitions.
    fn names_in(&mut self, t: TermId, seen: &mut FxHashSet<TermId>, out: &mut Vec<usize>) {
        if !seen.insert(t) {
            return;
        }
        if let Some(d) = self.def_of(t) {
            out.push(d);
            return;
        }
        let st = self.st;
        for &a in st.args(t) {
            self.names_in(a, seen, out);
        }
    }

    /// Walk the body `p` of an epsilon type beside `c`, one side of a
    /// critical formula of the type, for the definitions that the side
    /// needs: an instance of the choice axiom of the type is `c` once the
    /// names met on the way are replaced by their terms, where one of the
    /// two writes a term out and the other writes a name. A variable of
    /// the body takes whatever `c` has at its place, named or not; a ground
    /// part of the body is printed as in `c`. False if `c` is not an
    /// instance of `p`.
    fn instance_form(&mut self, p: FId, c: FId, m: &mut Match) -> bool {
        let st = self.st;
        if st.form_is_ground(p) {
            return p == c;
        }
        if !m.forms.insert((p, c)) {
            return true;
        }
        match (&st.forms[p as usize], &st.forms[c as usize]) {
            (FNode::Atom(a), FNode::Atom(b)) => {
                let (a, b) = (&st.atoms[*a as usize], &st.atoms[*b as usize]);
                a.pred == b.pred
                    && a.args.len() == b.args.len()
                    && a.args.iter().zip(b.args.iter()).all(|(&x, &y)| self.instance_term(x, y, m))
            }
            (FNode::Not(a), FNode::Not(b)) => self.instance_form(*a, *b, m),
            (FNode::And(xs), FNode::And(ys)) | (FNode::Or(xs), FNode::Or(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys.iter()).all(|(&x, &y)| self.instance_form(x, y, m))
            }
            (FNode::Imp(a, b), FNode::Imp(x, y)) | (FNode::Iff(a, b), FNode::Iff(x, y)) => {
                self.instance_form(*a, *x, m) && self.instance_form(*b, *y, m)
            }
            _ => false,
        }
    }

    /// `instance_form` on a term.
    fn instance_term(&mut self, p: TermId, c: TermId, m: &mut Match) -> bool {
        let st = self.st;
        if st.is_ground(p) {
            return p == c;
        }
        if !m.terms.insert((p, c)) {
            return true;
        }
        match &st.terms[p as usize].node {
            TermNode::Var(0) if m.eps.is_some() => {
                if m.eps != Some(c) {
                    return false;
                }
                m.need.extend(self.def_of(c));
                true
            }
            TermNode::Var(_) => true,
            TermNode::App(f, pargs) => {
                let TermNode::App(g, cargs) = &st.terms[c as usize].node else { return false };
                if f != g || pargs.len() != cargs.len() {
                    return false;
                }
                m.need.extend(self.def_of(p));
                m.need.extend(self.def_of(c));
                pargs.iter().zip(cargs.iter()).all(|(&x, &y)| self.instance_term(x, y, m))
            }
        }
    }

    /// The definitions that the critical formula `f` of the epsilon term
    /// `e`, of type `k`, needs beside the choice axiom of `k`: those of the
    /// walks of its two sides (`instance_form`); `all` if a walk fails.
    fn critical_defs(&mut self, k: u32, e: TermId, f: FId, all: &[usize]) -> Vec<usize> {
        let st = self.st;
        let body = st.types[k as usize].body;
        let &FNode::Imp(at, ae) = &st.forms[f as usize] else { return self.closure(all) };
        let mut witness = Match::default();
        let mut epsilon = Match { eps: Some(e), ..Match::default() };
        if self.instance_form(body, at, &mut witness) && self.instance_form(body, ae, &mut epsilon) {
            witness.need.into_iter().chain(epsilon.need).collect()
        } else {
            self.closure(all)
        }
    }

    /// Walk the formula `f` of the problem, at polarity `pol` (as
    /// `crate::translate` has it), beside its translation `c`, for the
    /// definitions that the translation needs. The formula names no term:
    /// where it has a term written out, the translation needs the
    /// definition of the name it has there. Where it has a variable of
    /// existential force, the translation has the epsilon term of the
    /// variable, which the choice axiom of its type writes out. Where it
    /// has a variable of universal force, the translation may have any
    /// term, unless a quantifier of existential force binds the variable
    /// in its scope: the choice axiom of that quantifier writes out the
    /// epsilon term of the variable too. `scope` has the variables bound
    /// around `f`, outer ones first, each with its force. False if `c` is
    /// not the translation of `f`.
    fn source_form<'f>(
        &mut self,
        f: &'f PForm,
        c: FId,
        pol: i8,
        scope: &mut Vec<(&'f str, bool)>,
        tr: &mut Translation,
    ) -> bool {
        let st = self.st;
        let node = &st.forms[c as usize];
        match f {
            PForm::True => matches!(node, FNode::True),
            PForm::False => matches!(node, FNode::False),
            PForm::Atom(..) | PForm::Eq(..) => {
                let (pred, args): (&str, Vec<&PTerm>) = match f {
                    PForm::Atom(p, args) => (p, args.iter().collect()),
                    PForm::Eq(a, b) => ("=", vec![a, b]),
                    _ => unreachable!(),
                };
                let FNode::Atom(a) = node else { return false };
                let atom = &st.atoms[*a as usize];
                st.syms[atom.pred as usize].name == pred
                    && atom.args.len() == args.len()
                    && args.iter().zip(atom.args.iter()).all(|(t, &x)| self.source_term(t, x, scope, tr))
            }
            PForm::Not(a) => match node {
                FNode::Not(x) => self.source_form(a, *x, -pol, scope, tr),
                _ => false,
            },
            PForm::And(xs) | PForm::Or(xs) => {
                let and = matches!(f, PForm::And(_));
                // as the store makes them: no operand is the unit, one is itself
                match (xs.len(), node) {
                    (0, FNode::True) => and,
                    (0, FNode::False) => !and,
                    (1, _) => self.source_form(&xs[0], c, pol, scope, tr),
                    (n, FNode::And(ys)) | (n, FNode::Or(ys)) if and == matches!(node, FNode::And(_)) => {
                        n == ys.len()
                            && xs.iter().zip(ys.iter()).all(|(x, &y)| self.source_form(x, y, pol, scope, tr))
                    }
                    _ => false,
                }
            }
            PForm::Imp(a, b) => match node {
                FNode::Imp(x, y) => {
                    self.source_form(a, *x, -pol, scope, tr) && self.source_form(b, *y, pol, scope, tr)
                }
                _ => false,
            },
            PForm::Iff(a, b) => match node {
                FNode::Iff(x, y) => {
                    self.source_form(a, *x, 0, scope, tr) && self.source_form(b, *y, 0, scope, tr)
                }
                _ => false,
            },
            PForm::Forall(vars, body) | PForm::Exists(vars, body) => {
                let force = existential(matches!(f, PForm::Exists(..)), pol);
                let n = scope.len();
                scope.extend(vars.iter().map(|v| (v.as_str(), force)));
                let aligned = self.source_form(body, c, pol, scope, tr);
                scope.truncate(n);
                aligned
            }
        }
    }

    /// `source_form` on a term.
    fn source_term(&mut self, t: &PTerm, c: TermId, scope: &[(&str, bool)], tr: &mut Translation) -> bool {
        let st = self.st;
        match t {
            PTerm::Var(v) => {
                let Some(i) = scope.iter().rposition(|(n, _)| n == v) else { return false };
                if scope[i].1 {
                    let Some(k) = st.eps_type(c) else { return false };
                    tr.types.insert(k);
                    tr.need.extend(self.def_of(c));
                } else if scope[..i].iter().any(|&(_, force)| force) {
                    // inside a quantifier of existential force
                    tr.need.extend(self.def_of(c));
                }
                true
            }
            PTerm::App(f, args) => {
                let TermNode::App(g, cargs) = &st.terms[c as usize].node else { return false };
                if st.syms[*g as usize].name != *f || cargs.len() != args.len() {
                    return false;
                }
                tr.need.extend(self.def_of(c));
                args.iter().zip(cargs.iter()).all(|(a, &x)| self.source_term(a, x, scope, tr))
            }
            PTerm::Eps(..) => {
                // an epsilon term of the problem: every name in it
                tr.written = true;
                let mut names = Vec::new();
                self.names_in(c, &mut FxHashSet::default(), &mut names);
                tr.need.extend(self.closure(&names));
                true
            }
        }
    }

    /// What the translation of the input `inp` needs (`source_form`), from
    /// its statements: the statement of an axiom, or the conjectures that
    /// it denies together. `None` if the walk fails.
    fn translation_needs(&mut self, stmts: &[Statement], inp: &Input) -> Option<Translation> {
        let st = self.st;
        let mut tr = Translation::default();
        let (pol, parts): (i8, Vec<FId>) = if inp.role == Role::Conjecture {
            let FNode::Not(x) = &st.forms[inp.form as usize] else { return None };
            match &st.forms[*x as usize] {
                _ if inp.sources.len() == 1 => (-1, vec![*x]),
                FNode::And(ys) if ys.len() == inp.sources.len() => (-1, ys.to_vec()),
                _ => return None,
            }
        } else {
            (1, vec![inp.form])
        };
        for (&s, c) in inp.sources.iter().zip(parts) {
            let form = &stmts[s].form;
            // free variables are universally closed
            let mut free = Vec::new();
            free_vars(form, &mut Vec::new(), &mut free);
            let mut scope: Vec<(&str, bool)> =
                free.iter().map(|v| (v.as_str(), existential(false, pol))).collect();
            if !self.source_form(form, c, pol, &mut scope, &mut tr) {
                return None;
            }
        }
        tr.types.iter().all(|k| inp.choice.contains(k)).then_some(tr)
    }

    /// Are the literals `lits` (atoms with the values they have) contradictory
    /// in logic with equality, as printed: each named term a constant, but
    /// those of `defined`, which are their terms (all of them without
    /// `defined`)?
    fn contradictory(&mut self, lits: &[Lit], defined: Option<&FxHashSet<usize>>) -> bool {
        let st = self.st;
        let mut cc = Printed::default();
        let mut atoms = Vec::new();
        for &(a, holds) in lits {
            let info = &st.atoms[a as usize];
            let args: Vec<usize> = info.args.iter().map(|&t| self.cc_node(&mut cc, t, defined)).collect();
            let eq = args.len() == 2 && st.syms[info.pred as usize].name == "=";
            atoms.push((info.pred, eq, args, holds));
        }
        for (_, eq, args, holds) in &atoms {
            if *eq && *holds {
                cc.union(args[0], args[1]);
            }
        }
        cc.close();
        let mut seen: FxHashSet<(SymId, Vec<usize>, bool)> = FxHashSet::default();
        for (pred, eq, args, holds) in atoms {
            let args: Vec<usize> = args.into_iter().map(|a| cc.find(a)).collect();
            if eq {
                if !holds && args[0] == args[1] {
                    return true;
                }
            } else {
                if seen.contains(&(pred, args.clone(), !holds)) {
                    return true;
                }
                seen.insert((pred, args, holds));
            }
        }
        false
    }

    /// The node of the term `t` in `cc` (`contradictory`).
    fn cc_node(&mut self, cc: &mut Printed, t: TermId, defined: Option<&FxHashSet<usize>>) -> usize {
        if let Some(&i) = cc.index.get(&t) {
            return i;
        }
        let st = self.st;
        let constant = defined.is_some_and(|ds| self.def_of(t).is_some_and(|d| !ds.contains(&d)));
        let mut app = None;
        if let TermNode::App(f, args) = &st.terms[t as usize].node
            && !args.is_empty()
            && !constant
        {
            app = Some((*f, args.iter().map(|&a| self.cc_node(cc, a, defined)).collect()));
        }
        let i = cc.parent.len();
        cc.parent.push(i);
        cc.index.insert(t, i);
        if let Some((f, args)) = app {
            cc.apps.push((i, f, args));
        }
        i
    }

    /// The definitions, among the named terms `all` and those their
    /// definitions name, that make each of `branches` contradictory: none if
    /// the names as constants do, else as few as do, each needed; all of
    /// them if they do not.
    fn needed_defs(&mut self, all: &[usize], branches: &[Vec<Lit>]) -> Vec<usize> {
        let all = self.closure(all);
        let none = FxHashSet::default();
        if all.is_empty() || branches.iter().all(|b| self.contradictory(b, Some(&none))) {
            return Vec::new();
        }
        let mut keep: FxHashSet<usize> = all.iter().copied().collect();
        if !branches.iter().all(|b| self.contradictory(b, Some(&keep))) {
            return all;
        }
        for &d in &all {
            keep.remove(&d);
            if !branches.iter().all(|b| self.contradictory(b, Some(&keep))) {
                keep.insert(d);
            }
        }
        keep.into_iter().collect()
    }

    /// Add to each branch, a conjunction of literals, that `f` has the value
    /// `holds`, splitting the branches at disjunctions and dropping those
    /// that become contradictory in propositional logic. False if that makes
    /// more than `MAX_BRANCHES` branches or `MAX_LITERALS` literals, or
    /// takes more than `splits` splits.
    fn split(&self, f: FId, holds: bool, branches: &mut Vec<Vec<Lit>>, splits: &mut usize) -> bool {
        if branches.is_empty() {
            return true;
        }
        if *splits == 0 {
            return false;
        }
        *splits -= 1;
        let st = self.st;
        match &st.forms[f as usize] {
            FNode::True | FNode::False => {
                if matches!(st.forms[f as usize], FNode::True) != holds {
                    branches.clear();
                }
                true
            }
            FNode::Atom(a) => {
                branches.retain_mut(|b| {
                    if b.contains(&(*a, !holds)) {
                        return false;
                    }
                    b.push((*a, holds));
                    true
                });
                branches.iter().map(Vec::len).sum::<usize>() <= MAX_LITERALS
            }
            FNode::Not(x) => self.split(*x, !holds, branches, splits),
            FNode::And(xs) | FNode::Or(xs) => {
                if matches!(st.forms[f as usize], FNode::And(_)) == holds {
                    xs.iter().all(|&x| self.split(x, holds, branches, splits))
                } else {
                    self.either(xs.iter().map(|&x| vec![(x, holds)]).collect(), branches, splits)
                }
            }
            &FNode::Imp(a, b) => {
                if holds {
                    self.either(vec![vec![(a, false)], vec![(b, true)]], branches, splits)
                } else {
                    self.split(a, true, branches, splits) && self.split(b, false, branches, splits)
                }
            }
            &FNode::Iff(a, b) => {
                let alts = vec![vec![(a, true), (b, holds)], vec![(a, false), (b, !holds)]];
                self.either(alts, branches, splits)
            }
        }
    }

    /// `split` into the alternatives `alts`, each formulas with their values.
    fn either(&self, alts: Vec<Vec<(FId, bool)>>, branches: &mut Vec<Vec<Lit>>, splits: &mut usize) -> bool {
        let mut out = Vec::new();
        for alt in alts {
            let mut bs = branches.clone();
            if !alt.into_iter().all(|(g, holds)| self.split(g, holds, &mut bs, splits)) {
                return false;
            }
            out.extend(bs);
            if out.len() > MAX_BRANCHES {
                return false;
            }
        }
        *branches = out;
        true
    }

    /// The record of the formula `f`, if it is valid in itself as far as
    /// `split` and congruence closure see: it needs no parent. A tautology,
    /// or else valid in logic with equality: a leaf of its theory if it holds
    /// by congruence on the names, or an equality lemma from the definitions
    /// of the names whose terms it needs.
    fn valid(&mut self, f: FId) -> Option<usize> {
        if !self.valid_leaves {
            return None;
        }
        let mut branches = vec![Vec::new()];
        let mut splits = MAX_SPLITS;
        if !self.split(f, false, &mut branches, &mut splits)
            || !branches.iter().all(|b| self.contradictory(b, None))
        {
            return None;
        }
        let mut u = Uses::default();
        let formula = self.form(f, None, &mut u);
        if branches.is_empty() {
            return Some(self.add(Rec {
                lang: "fof",
                name: None,
                role: "plain",
                formula,
                source: Source::Fixed("introduced(tautology,[],[])".into()),
                parents: Vec::new(),
                uses: u,
            }));
        }
        let defs = self.needed_defs(&u.defs, &branches);
        Some(self.lemma(formula, u, defs))
    }

    /// The record of an equality lemma, printed `formula`, which needs the
    /// definitions `defs`: a leaf of the theory of equality if none.
    fn lemma(&mut self, formula: String, u: Uses, defs: Vec<usize>) -> usize {
        if !defs.is_empty() {
            return self.step("equality_lemma", formula, u, Vec::new(), defs);
        }
        self.add(Rec {
            lang: "fof",
            name: None,
            role: "plain",
            formula,
            source: Source::Fixed(tptp::THEORY_EQUALITY.into()),
            parents: Vec::new(),
            uses: u,
        })
    }

    /// A step from `parents` (choice axioms among them) and the definitions
    /// of the named terms `defs` to `formula`.
    fn step(
        &mut self,
        rule: &'static str,
        formula: String,
        u: Uses,
        mut parents: Vec<usize>,
        defs: Vec<usize>,
    ) -> usize {
        let mut defs = defs;
        defs.sort_unstable();
        defs.dedup();
        for d in defs {
            let r = self.def_rec(d);
            parents.push(r);
        }
        self.add(Rec {
            lang: "fof",
            name: None,
            role: "plain",
            formula,
            source: Source::Inference(rule, "status(thm)".into()),
            parents,
            uses: u,
        })
    }
}

/// Print the proof between the SZS output lines; with `graph`, then also
/// as a DOT graph.
pub fn print(st: &Store, problem: &Problem, proof: &Proof, graph: bool) {
    let name = &problem.name;
    let mut p = Printer::new(st, problem, proof);
    let mut negated = Vec::new();
    let premises = p.premises(problem, proof, &mut negated);
    let root = p.add(Rec {
        lang: "fof",
        name: None,
        role: "plain",
        formula: "$false".into(),
        source: Source::Inference("propositional_refutation", "status(thm)".into()),
        parents: premises,
        uses: Uses::default(),
    });
    let order = p.output_order(root, &negated);
    let names = p.record_names(&problem.statements, &order);
    println!("% SZS output start Proof for {}", name);
    p.print_records(&order, &names);
    println!(
        "% The refutation uses {} of the {} input formulas and {} of the {} critical instances generated.",
        proof.inputs.len(),
        problem.assumptions(),
        proof.core.len(),
        proof.generated
    );
    if !proof.lemmas.is_empty() {
        println!("% It uses {} equality lemmas, checked by congruence closure.", proof.lemmas.len());
    }
    match proof.checked {
        Some(l) => println!(
            "% The last step is a propositional refutation of {} clauses, checked by reverse unit propagation ({} lemmas).",
            proof.clauses, l
        ),
        None => println!(
            "% The last step is a propositional refutation reported by the SAT solver, not independently checked."
        ),
    }
    println!("% SZS output end Proof for {}", name);
    if graph {
        print_graph(&p.recs, &order, &names);
    }
}

/// Print the epsilon translation of the problem (`--print-translation`):
/// the records that a proof with every input formula prints before its
/// critical formulas. They are the formulas of the problem, the choice
/// axioms of the epsilon symbols that the translation relies on, and the
/// translation of each input formula (a ground formula without
/// quantifiers is its own translation). A problem with epsilon terms of
/// its own also has their schemas, which the searches read with its
/// formulas: they are printed as the critical formulas they are.
pub fn print_translation(st: &mut Store, problem: &Problem) {
    let schemas = problem.inputs.iter().filter_map(|i| i.critical);
    let core = schemas.map(|(e, t)| (e, t, st.critical(e, t))).collect();
    let st = &*st;
    let all = Proof {
        inputs: (0..problem.inputs.len()).filter(|&i| problem.inputs[i].critical.is_none()).collect(),
        defined: Vec::new(),
        core,
        lemmas: Vec::new(),
        generated: 0,
        clauses: 0,
        checked: None,
    };
    let mut p = Printer::new(st, problem, &all);
    // each formula with its translation, valid or not
    p.valid_leaves = false;
    let mut negated = Vec::new();
    let premises = p.premises(problem, &all, &mut negated);
    // a last record, not printed, so that the order has every premise
    let root = p.add(Rec {
        lang: "fof",
        name: None,
        role: "plain",
        formula: String::new(),
        source: Source::Fixed(String::new()),
        parents: premises,
        uses: Uses::default(),
    });
    let mut order = p.output_order(root, &negated);
    order.retain(|&r| r != root);
    let names = p.record_names(&problem.statements, &order);
    let list = if problem.sorts.is_some() { "ListOfFormulae" } else { "ListOfFOF" };
    println!("% SZS output start {list} for {}", problem.name);
    p.print_records(&order, &names);
    println!("% SZS output end {list} for {}", problem.name);
}

/// The records of a proof as a DOT graph: a node for each, with its name
/// and how it was made (the role of a formula of the problem), and an edge
/// from each of its parents.
fn print_graph(recs: &[Rec], order: &[usize], names: &[String]) {
    let quote = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    println!("digraph proof {{");
    println!("  node [shape=box];");
    for &r in order {
        let rec = &recs[r];
        let how = match &rec.source {
            Source::Fixed(s) if s.starts_with("file(") => rec.role,
            Source::Fixed(s) => introduced(s),
            Source::Inference(rule, _) => rule,
        };
        let name = quote(&names[r]);
        println!("  \"{name}\" [label=\"{name}\\n{}\"];", quote(how));
        for &q in &rec.parents {
            println!("  \"{}\" -> \"{name}\";", quote(&names[q]));
        }
    }
    println!("}}");
}

/// What a source `introduced(what,..)` introduces: `tautology`,
/// `definition`, or for a leaf of a theory the theory, `theory(equality)`.
fn introduced(source: &str) -> &str {
    let rest = source.strip_prefix("introduced(").unwrap_or(source);
    let (what, info) = first_arg(rest);
    match info.strip_prefix('[') {
        Some(info) if what == "theory" && !info.starts_with(']') => first_arg(info).0,
        _ => what,
    }
}

/// The first of the arguments `s` (`a,b)` or `a]`), and those after it.
fn first_arg(s: &str) -> (&str, &str) {
    let mut depth = 0;
    for (i, c) in s.char_indices() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' if depth == 0 => return (&s[..i], ""),
            ')' | ']' => depth -= 1,
            ',' if depth == 0 => return (&s[..i], &s[i + 1..]),
            _ => {}
        }
    }
    (s, "")
}

/// The names of the symbols of the store, but the epsilon symbols.
fn symbol_names(st: &Store) -> FxHashSet<&str> {
    st.syms.iter().filter(|s| !matches!(s.kind, SymKind::Eps(_))).map(|s| s.name.as_str()).collect()
}

/// The most entries of the tables of a printed model.
const MODEL_ENTRIES: usize = 100_000;

/// Print a finite model between the SZS output lines, in the TPTP format
/// of finite interpretations: the domain, then a formula per function and
/// predicate symbol of the statements, which gives its table. The
/// elements are named `d0`, `d1`, ... (another prefix if the problem uses
/// that one); when the search says which term an element is, a comment
/// says so.
pub fn print_model(st: &Store, problem: &Problem, m: &Structure) {
    let syms = symbol_names(st);
    let d = fresh_prefix(&["d", "e", "dom"], &syms);
    let elem = |v: u32| format!("{d}{v}");
    // the symbols of the statements, in order of first occurrence
    let mut symbols: Vec<(String, u32, bool)> = Vec::new();
    for s in &problem.statements {
        statement_symbols(&s.form, &mut symbols);
    }
    println!("% SZS output start FiniteModel for {}", problem.name);
    let all: Vec<String> = (0..m.n).map(|v| format!("X = {}", elem(v))).collect();
    let all = if all.len() == 1 { all[0].clone() } else { format!("({})", all.join(" | ")) };
    println!("fof(domain,fi_domain,! [X] : {all}).");
    if !m.terms.is_empty() {
        print_elements(st, m, &elem);
    }
    let mut names: FxHashSet<String> = ["domain".to_string()].into_iter().collect();
    let mut left = MODEL_ENTRIES;
    for (k, (name, arity, pred)) in symbols.iter().enumerate() {
        let Some(f) = st.find_sym(name, *arity, *pred) else { continue };
        let Some(size) = m.table_size(*arity) else { continue };
        let record = if names.insert(name.clone()) { name.clone() } else { format!("symbol{k}") };
        let mut entries = Vec::new();
        // the tuples in lexicographic order
        let n = m.n as usize;
        for k in 0..size.min(left) {
            let args: Vec<u32> = (0..*arity).map(|j| (k / n.pow(*arity - 1 - j) % n) as u32).collect();
            let i = m.index(&args);
            let text: Vec<String> = args.iter().map(|&v| elem(v)).collect();
            let head = if text.is_empty() { name.clone() } else { format!("{name}({})", text.join(",")) };
            entries.push(if *pred {
                let holds = m.preds.get(&f).and_then(|t| t.get(i).copied()).unwrap_or(false);
                if holds { head } else { format!("~ {head}") }
            } else {
                let value = m.funcs.get(&f).and_then(|t| t.get(i).copied()).unwrap_or(0);
                format!("{head} = {}", elem(value))
            });
        }
        left -= entries.len();
        let role = if *pred { "fi_predicates" } else { "fi_functors" };
        if entries.len() == 1 {
            println!("fof({record},{role},{}).", entries[0]);
        } else if !entries.is_empty() {
            println!("fof({record},{role},({})).", entries.join(" & "));
        }
        if entries.len() < size {
            println!("% ... (table cut)");
            break;
        }
    }
    println!("% SZS output end FiniteModel for {}", problem.name);
}

/// Comments that say which closed term each element is, and what the
/// epsilon symbols in them stand for.
fn print_elements(st: &Store, m: &Structure, elem: &dyn Fn(u32) -> String) {
    let (terms, lines) = show_terms(st, &m.terms);
    for (v, t) in terms.iter().enumerate() {
        println!("% {} is {t}", elem(v as u32));
    }
    for line in lines {
        println!("{line}");
    }
}

/// Terms as a proof prints them, its prefix for the epsilon symbols
/// included, and comment lines that say what the epsilon symbols in them
/// stand for, those in their bodies too: `% eps0(X1) = @+[X0] : r(X0,X1)`.
pub fn show_terms(st: &Store, terms: &[TermId]) -> (Vec<String>, Vec<String>) {
    let mut p = Printer::plain(st, fresh_prefix(&["eps", "epsilon", "sK_eps"], &symbol_names(st)));
    let mut u = Uses::default();
    let shown = terms.iter().map(|&t| p.term(t, None, &mut u)).collect();
    let lines = p.type_lines(u.types);
    (shown, lines)
}

/// Print clauses of the input formulas (`--print-clauses`) between the SZS
/// output lines, each inferred from the formulas of its input with the
/// status `esa`: read as Skolem functions, the epsilon symbols make the
/// clauses as satisfiable as the formulas. The clauses of the schema of
/// an epsilon term of the problem (`crate::raw`) come from no formula:
/// they are the choice axiom of the symbol of the term, an axiom of the
/// choice operator `@+` that the problem uses, and are printed as such:
/// `introduced(theory,[theory(choice)],[])`, an internal source of a type
/// of the TPTP syntax. With them, and without equality, the clauses are
/// unsatisfiable exactly when critical formulas refute the problem. The
/// predicates `$defN` that name subformulas are renamed, as the epsilon
/// symbols are. Comment lines say what the epsilon symbols stand for.
pub fn print_clauses(st: &Store, problem: &Problem, clauses: &[(u32, InputClause)]) {
    let mut syms = symbol_names(st);
    let eps = fresh_prefix(&["eps", "epsilon", "sK_eps"], &syms);
    syms.insert(eps.as_str());
    let def = fresh_prefix(&["def", "epic_def", "sK_def"], &syms);
    let taken: FxHashSet<&str> = problem.statements.iter().map(|s| s.name.as_str()).collect();
    let cname = fresh_prefix(&["c", "cl", "epic_c"], &taken);
    let mut p = Printer::plain(st, eps);
    let mut u = Uses::default();
    println!("% SZS output start ListOfCNF for {}", problem.name);
    for (k, (i, c)) in clauses.iter().enumerate() {
        let mut lits = Vec::new();
        for &(a, sign) in &c.lits {
            let atom = &st.atoms[a as usize];
            let args: Vec<String> = atom.args.iter().map(|&t| p.term(t, None, &mut u)).collect();
            let name = &st.syms[atom.pred as usize].name;
            lits.push(if name == "=" && args.len() == 2 {
                format!("{} {} {}", args[0], if sign { "=" } else { "!=" }, args[1])
            } else {
                let name = name.strip_prefix("$def").map_or_else(|| name.clone(), |n| format!("{def}{n}"));
                let head = if args.is_empty() { name } else { format!("{name}({})", args.join(",")) };
                if sign { head } else { format!("~ {head}") }
            });
        }
        let input = &problem.inputs[*i as usize];
        let role = if input.role == Role::Axiom { "plain" } else { "negated_conjecture" };
        let parents: Vec<&str> = input.sources.iter().map(|&s| problem.statements[s].name.as_str()).collect();
        let source = match input.critical {
            Some(_) => "introduced(theory,[theory(choice)],[])".to_string(),
            None => format!("inference(clausify,[status(esa)],[{}])", parents.join(",")),
        };
        println!("cnf({cname}{},{role},({}),{source}).", k + 1, lits.join(" | "));
    }
    for line in p.type_lines(u.types) {
        println!("{line}");
    }
    println!("% SZS output end ListOfCNF for {}", problem.name);
}

/// The function and predicate symbols of a statement, as (name, arity,
/// is a predicate), added to `out` if new.
pub fn statement_symbols(f: &PForm, out: &mut Vec<(String, u32, bool)>) {
    fn add(name: &str, arity: usize, pred: bool, out: &mut Vec<(String, u32, bool)>) {
        let key = (name.to_string(), arity as u32, pred);
        if !out.contains(&key) {
            out.push(key);
        }
    }
    fn term(t: &PTerm, out: &mut Vec<(String, u32, bool)>) {
        match t {
            PTerm::Var(_) => {}
            PTerm::App(f, args) => {
                add(f, args.len(), false, out);
                args.iter().for_each(|a| term(a, out));
            }
            PTerm::Eps(_, body) => statement_symbols(body, out),
        }
    }
    match f {
        PForm::True | PForm::False => {}
        PForm::Atom(p, args) => {
            add(p, args.len(), true, out);
            args.iter().for_each(|a| term(a, out));
        }
        PForm::Eq(a, b) => {
            term(a, out);
            term(b, out);
        }
        PForm::Not(a) => statement_symbols(a, out),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| statement_symbols(x, out)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            statement_symbols(a, out);
            statement_symbols(b, out);
        }
        PForm::Forall(_, b) | PForm::Exists(_, b) => statement_symbols(b, out),
    }
}

/// The formulas that the proof prints, each with the number of times: those
/// of its steps, and the bodies of the epsilon types they mention (four
/// times each: twice in full, and at Y and at the epsilon term).
fn printed_formulas(st: &Store, inputs: &[Input], proof: &Proof) -> Vec<(FId, u64)> {
    let mut roots: Vec<(FId, u64)> = Vec::new();
    let mut types: Vec<u32> = Vec::new();
    for &i in &proof.inputs {
        roots.push((inputs[i].form, 1));
        types.extend_from_slice(&inputs[i].choice);
    }
    for &(e, _, f) in &proof.core {
        roots.push((f, 1));
        types.extend(st.eps_type(e));
    }
    roots.extend(proof.lemmas.iter().map(|l| (l.1, 1)));
    // the types those mention, and the types theirs mention
    let mut seen_t: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = Vec::new();
    let mut fstack: Vec<FId> = roots.iter().map(|r| r.0).collect();
    let mut seen_f: FxHashSet<FId> = FxHashSet::default();
    let mut tseen: FxHashSet<u32> = types.iter().copied().collect();
    let mut tqueue: Vec<u32> = types.clone();
    loop {
        while let Some(f) = fstack.pop() {
            if !seen_f.insert(f) {
                continue;
            }
            match &st.forms[f as usize] {
                FNode::Atom(a) => stack.extend(st.atoms[*a as usize].args.iter().copied()),
                FNode::Not(a) => fstack.push(*a),
                FNode::And(xs) | FNode::Or(xs) => fstack.extend(xs.iter().copied()),
                FNode::Imp(a, b) | FNode::Iff(a, b) => fstack.extend([*a, *b]),
                FNode::True | FNode::False => {}
            }
        }
        while let Some(t) = stack.pop() {
            if !seen_t.insert(t) {
                continue;
            }
            if let Some(k) = st.eps_type(t)
                && tseen.insert(k)
            {
                tqueue.push(k);
            }
            stack.extend(st.args(t).iter().copied());
        }
        match tqueue.pop() {
            Some(k) => {
                let b = st.types[k as usize].body;
                roots.push((b, 4));
                fstack.push(b);
            }
            None => break,
        }
    }
    roots
}

impl<'a> Printer<'a> {
    /// A printer for the formulas of a proof, with prefixes for the epsilon
    /// symbols and the named terms that the problem does not use, and the
    /// terms to name.
    fn new(st: &'a Store, problem: &Problem, proof: &Proof) -> Self {
        let mut syms = symbol_names(st);
        let eps = fresh_prefix(&["eps", "epsilon", "sK_eps"], &syms);
        syms.insert(eps.as_str());
        let tdef = fresh_prefix(&["t", "sT", "epsterm"], &syms);
        let mut p = Printer {
            st,
            eps,
            tdef,
            named: FxHashSet::default(),
            names: FxHashMap::default(),
            defs: Vec::new(),
            recs: Vec::new(),
            choice: FxHashMap::default(),
            leaves: FxHashMap::default(),
            first_order: FxHashMap::default(),
            valid_leaves: true,
        };
        p.plan_names(&printed_formulas(st, &problem.inputs, proof));
        p
    }

    /// A printer of terms and formulas without named terms, whose epsilon
    /// symbols have the prefix `eps`.
    fn plain(st: &'a Store, eps: String) -> Self {
        Printer {
            st,
            eps,
            tdef: String::new(),
            named: FxHashSet::default(),
            names: FxHashMap::default(),
            defs: Vec::new(),
            recs: Vec::new(),
            choice: FxHashMap::default(),
            leaves: FxHashMap::default(),
            first_order: FxHashMap::default(),
            valid_leaves: true,
        }
    }

    /// Comment lines that say what the epsilon symbols of the types `todo`
    /// stand for, and those of their bodies, in the order of the types.
    fn type_lines(&mut self, mut todo: Vec<u32>) -> Vec<String> {
        let st = self.st;
        let mut types: Vec<u32> = Vec::new();
        while let Some(k) = todo.pop() {
            if !types.contains(&k) {
                types.push(k);
                let mut u = Uses::default();
                self.form(st.types[k as usize].body, None, &mut u);
                todo.extend(u.types);
            }
        }
        types.sort_unstable();
        let mut lines = Vec::new();
        for k in types {
            let ty = &st.types[k as usize];
            let params = (1..=ty.nparams).map(|i| format!("X{i}")).collect();
            let body = self.form(ty.body, None, &mut Uses::default());
            lines.push(format!("% {} = @+[X0] : {body}", self.app(ty.sym, params)));
        }
        lines
    }

    /// The names of the records in `order`: their own for the formulas of
    /// the problem, the others numbered with a prefix that none of those
    /// uses. A formula of the problem whose name an earlier one has is
    /// numbered as well (its source `file(..)` keeps its name): the names of
    /// a derivation are unique.
    fn record_names(&self, stmts: &[Statement], order: &[usize]) -> Vec<String> {
        let taken: FxHashSet<&str> = stmts.iter().map(|s| s.name.as_str()).collect();
        let rname = fresh_prefix(&["f", "e", "epic"], &taken);
        let mut names: Vec<String> = vec![String::new(); self.recs.len()];
        let mut used: FxHashSet<&str> = FxHashSet::default();
        let mut count = 0;
        for &r in order {
            names[r] = match &self.recs[r].name {
                Some(s) if used.insert(s.as_str()) => s.clone(),
                _ => {
                    count += 1;
                    format!("{}{}", rname, count)
                }
            };
        }
        names
    }

    /// Print the records in `order`, one annotated formula each.
    fn print_records(&self, order: &[usize], names: &[String]) {
        for &r in order {
            let rec = &self.recs[r];
            let source = match &rec.source {
                Source::Fixed(s) => s.clone(),
                Source::Inference(rule, info) => {
                    let ps: Vec<&str> = rec.parents.iter().map(|&q| names[q].as_str()).collect();
                    format!("inference({},[{}],[{}])", rule, info, ps.join(","))
                }
            };
            println!("{}({},{},{},{}).", rec.lang, names[r], rec.role, rec.formula, source);
        }
    }

    /// The premises of the propositional refutation: the translated input
    /// formulas and the critical formulas. `negated` gets the negated
    /// conjectures.
    fn premises(&mut self, problem: &Problem, proof: &Proof, negated: &mut Vec<usize>) -> Vec<usize> {
        let Problem { statements: stmts, inputs, .. } = problem;
        let p = self;
        let mut premises = Vec::new();
        for &i in &proof.inputs {
            let inp = &inputs[i];
            // a translation valid in itself needs neither its formula nor a
            // choice axiom: the instances of the axioms of equality that εpic
            // adds, for example
            if inp.role != Role::Conjecture
                && !ground_qf(&stmts[inp.sources[0]].form)
                && let Some(r) = p.valid(inp.form)
            {
                premises.push(r);
                continue;
            }
            let src = if inp.role == Role::Conjecture {
                // the conjectures, negated together
                let conj: Vec<usize> = inp.sources.iter().map(|&s| p.leaf(stmts, s)).collect();
                let fs: Vec<String> =
                    inp.sources.iter().map(|&s| tptp::show_formula(stmts[s].written_form())).collect();
                let formula =
                    if fs.len() == 1 { format!("~ {}", fs[0]) } else { format!("~ ({})", fs.join(" & ")) };
                let r = p.add(Rec {
                    lang: "fof",
                    name: None,
                    role: "negated_conjecture",
                    formula,
                    source: Source::Inference("negate_conjecture", "status(cth)".into()),
                    parents: conj,
                    uses: Uses::default(),
                });
                negated.push(r);
                r
            } else {
                p.leaf(stmts, inp.sources[0])
            };
            let mut u = Uses::default();
            let formula = p.form(inp.form, None, &mut u);
            // a ground formula is its own translation, unless it names terms
            // (the other premises must spell its atoms the same way)
            if inp.role != Role::Conjecture && u.defs.is_empty() && ground_qf(&stmts[inp.sources[0]].form) {
                premises.push(src);
                continue;
            }
            // the choice axioms of the quantifiers of existential force whose
            // variables occur, and the definitions that the walk asks for;
            // all of them if it fails
            let needs = p.translation_needs(stmts, inp);
            let types: Vec<u32> = match &needs {
                Some(tr) if !tr.written => {
                    inp.choice.iter().copied().filter(|k| tr.types.contains(k)).collect()
                }
                _ => inp.choice.clone(),
            };
            let mut parents = vec![src];
            let mut named = Vec::new();
            for &k in &types {
                let r = p.choice_axiom(k);
                parents.push(r);
                named.extend_from_slice(&p.recs[r].uses.defs);
            }
            // the formula names no term: its instance and the choice axiom
            // meet once every name of the axiom is its term
            let mut defs = p.closure(&named);
            match needs {
                Some(tr) => defs.extend(tr.need),
                None => defs.extend(p.closure(&u.defs)),
            }
            let r = p.step("epsilon_translation", formula, u, parents, defs);
            premises.push(r);
        }
        for &(e, _, f) in &proof.core {
            if let Some(r) = p.valid(f) {
                premises.push(r);
                continue;
            }
            let k = p.st.eps_type(e).expect("critical instance of a non-epsilon term");
            let axiom = p.choice_axiom(k);
            let mut u = Uses::default();
            let formula = p.form(f, None, &mut u);
            let all = [&u.defs[..], &p.recs[axiom].uses.defs[..]].concat();
            let defs = p.critical_defs(k, e, f, &all);
            let r = p.step("critical_instance", formula, u, vec![axiom], defs);
            premises.push(r);
        }
        for (lits, f) in &proof.lemmas {
            let mut u = Uses::default();
            let formula = p.form(*f, None, &mut u);
            // valid in itself, unless it needs the terms behind its names
            let denied: Vec<Lit> = lits.iter().map(|&(a, sign)| (a, !sign)).collect();
            let defs = p.needed_defs(&u.defs, &[denied]);
            premises.push(p.lemma(formula, u, defs));
        }
        premises
    }

    /// The records that `root` depends on, each after its parents and after
    /// the records that introduce the symbols it mentions.
    fn output_order(&self, root: usize, negated: &[usize]) -> Vec<usize> {
        let p = self;
        let n = p.recs.len();
        let mut needed = vec![false; n];
        let mut todo = vec![root];
        while let Some(r) = todo.pop() {
            if !needed[r] {
                needed[r] = true;
                todo.extend(p.recs[r].parents.iter().copied());
            }
        }
        let before = |p: &Printer, r: usize| -> Vec<usize> {
            let rec = &p.recs[r];
            let mut v: Vec<usize> = Vec::new();
            for &k in &rec.uses.types {
                if let Some(&c) = p.choice.get(&k)
                    && c != r
                {
                    v.push(c);
                }
            }
            for &d in &rec.uses.defs {
                v.extend(p.defs[d].rec);
            }
            v.extend(rec.parents.iter().copied());
            v.retain(|&x| needed[x]);
            v
        };
        let mut state = vec![0u8; n];
        let mut order = Vec::new();
        // the problem's formulas first, in the order of the problem
        let mut leaves: Vec<(usize, usize)> = p.leaves.iter().map(|(&i, &r)| (i, r)).collect();
        leaves.sort_unstable();
        let mut stack = vec![(root, false)];
        stack.extend(negated.iter().rev().map(|&r| (r, false)));
        stack.extend(leaves.iter().rev().map(|&(_, r)| (r, false)));
        while let Some((r, expanded)) = stack.pop() {
            if expanded {
                if state[r] != 2 {
                    state[r] = 2;
                    order.push(r);
                }
                continue;
            }
            if state[r] != 0 {
                continue;
            }
            state[r] = 1;
            stack.push((r, true));
            for d in before(p, r).into_iter().rev() {
                if state[d] == 0 {
                    stack.push((d, false));
                }
            }
        }
        order
    }
}
