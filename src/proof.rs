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
//! - `$false` follows propositionally from those formulas (`thm`; the
//!   refutation is checked by reverse unit propagation).

use rustc_hash::{FxHashMap, FxHashSet};

use crate::search::Proof;
use crate::store::{FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use crate::tptp::{self, PForm, PTerm, Role, Statement};
use crate::translate::Input;

/// The cost of a definition record beyond its two sides, in symbols (about
/// 70 characters; from 2 to 32 the proofs of LCL403+2 and LCL017-1 change
/// by 5% at most, and 16 gives the smallest).
const DEF_COST: u64 = 16;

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
    /// Printed as a comment line before it.
    comment: Option<String>,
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
    /// Print terms in full, naming none (for comments).
    plain: bool,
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
        taken.iter().any(|n| n.len() > p.len() && n.starts_with(p) && n[p.len()..].bytes().all(|b| b.is_ascii_digit()))
    };
    let mut p = cands.iter().find(|p| !clash(p)).map(|p| p.to_string()).unwrap_or_else(|| cands[0].to_string());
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
        if args.is_empty() {
            name
        } else {
            format!("{}({})", name, args.join(","))
        }
    }

    /// The name of a large term (defined on first use).
    fn def_of(&mut self, t: TermId) -> Option<usize> {
        if self.plain {
            return None;
        }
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
                let (op, unit) = if matches!(st.forms[f as usize], FNode::And(_)) { (" & ", "$true") } else { (" | ", "$false") };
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
        if let Some(&r) = self.leaves.get(&i) {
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
            "negated_conjecture" => "negated_conjecture",
            _ => "plain",
        };
        let r = self.add(Rec {
            lang,
            name: Some(s.name.clone()),
            role,
            formula,
            source: Source::Fixed(source),
            parents: Vec::new(),
            uses: Uses::default(),
            comment: None,
        });
        self.leaves.insert(i, r);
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
            comment: None,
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
            comment: None,
        });
        self.choice.insert(k, r);
        r
    }

    /// The definition records of the named terms `ds` and those they use.
    fn def_recs(&mut self, ds: &[usize]) -> Vec<usize> {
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
        all.into_iter()
            .map(|d| {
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
                    comment: None,
                });
                self.defs[d].rec = Some(r);
                r
            })
            .collect()
    }

    /// A step from `parents` (choice axioms among them) to `formula`, with
    /// the definitions of the terms they name.
    fn step(&mut self, rule: &'static str, formula: String, u: Uses, mut parents: Vec<usize>) -> usize {
        let mut named = u.defs.clone();
        for &p in &parents {
            named.extend_from_slice(&self.recs[p].uses.defs);
        }
        let defs = self.def_recs(&named);
        parents.extend(defs);
        self.add(Rec {
            lang: "fof",
            name: None,
            role: "plain",
            formula,
            source: Source::Inference(rule, "status(thm)".into()),
            parents,
            uses: u,
            comment: None,
        })
    }
}

/// Print the proof between the SZS output lines.
pub fn print(st: &Store, name: &str, stmts: &[Statement], inputs: &[Input], proof: &Proof) {
    // names the problem does not use
    let mut syms: FxHashSet<&str> = FxHashSet::default();
    for s in &st.syms {
        if !matches!(s.kind, SymKind::Eps(_)) {
            syms.insert(s.name.as_str());
        }
    }
    let eps = fresh_prefix(&["eps", "epsilon", "sK_eps"], &syms);
    syms.insert(eps.as_str());
    let tdef = fresh_prefix(&["t", "sT", "epsterm"], &syms);
    let taken: FxHashSet<&str> = stmts.iter().map(|s| s.name.as_str()).collect();
    let rname = fresh_prefix(&["f", "e", "epic"], &taken);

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
        plain: false,
    };
    // which terms to name: those of the formulas printed, and of the bodies
    // of the types (four times each: twice in full, and at Y and at the
    // epsilon term)
    {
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
        for s in &proof.lemmas {
            roots.push((s.form, 1));
        }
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
                if let Some(k) = st.eps_type(t) {
                    if tseen.insert(k) {
                        tqueue.push(k);
                    }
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
        p.plan_names(&roots);
    }
    let mut premises = Vec::new();
    let mut input_rec: FxHashMap<usize, usize> = FxHashMap::default();
    let mut negated = Vec::new();
    for &i in &proof.inputs {
        let inp = &inputs[i];
        let src = if inp.role == Role::Conjecture {
            // the conjectures, negated together
            let conj: Vec<usize> = inp.sources.iter().map(|&s| p.leaf(stmts, s)).collect();
            let fs: Vec<String> = inp.sources.iter().map(|&s| tptp::show_formula(&stmts[s].form)).collect();
            let formula = if fs.len() == 1 { format!("~ {}", fs[0]) } else { format!("~ ({})", fs.join(" & ")) };
            let r = p.add(Rec {
                lang: "fof",
                name: None,
                role: "negated_conjecture",
                formula,
                source: Source::Inference("negate_conjecture", "status(cth)".into()),
                parents: conj,
                uses: Uses::default(),
                comment: None,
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
            input_rec.insert(i, src);
            continue;
        }
        let mut parents = vec![src];
        for &k in &inp.choice {
            parents.push(p.choice_axiom(k));
        }
        let r = p.step("epsilon_translation", formula, u, parents);
        premises.push(r);
        input_rec.insert(i, r);
    }
    let mut crit_rec = Vec::with_capacity(proof.core.len());
    for &(e, _, f) in &proof.core {
        let k = st.eps_type(e).expect("critical instance of a non-epsilon term");
        let axiom = p.choice_axiom(k);
        let mut u = Uses::default();
        let formula = p.form(f, None, &mut u);
        let r = p.step("critical_instance", formula, u, vec![axiom]);
        premises.push(r);
        crit_rec.push(r);
    }
    let root = if proof.lemmas.is_empty() {
        p.add(Rec {
            lang: "fof",
            name: None,
            role: "plain",
            formula: "$false".into(),
            source: Source::Inference("propositional_refutation", "status(thm)".into()),
            parents: premises,
            uses: Uses::default(),
            comment: None,
        })
    } else {
        // one step per derived clause, the empty clause last
        let mut step_rec: Vec<usize> = Vec::with_capacity(proof.lemmas.len());
        for s in &proof.lemmas {
            let mut u = Uses::default();
            let formula = p.form(s.form, None, &mut u);
            let mut parents: Vec<usize> = s.inputs.iter().map(|i| input_rec[i]).collect();
            parents.extend(s.steps.iter().map(|&j| step_rec[j]));
            parents.extend(s.insts.iter().map(|&k| crit_rec[k]));
            let r = p.step("epsilon_resolution", formula, u, parents);
            if !s.vars.is_empty() {
                p.plain = true;
                let mut cu = Uses::default();
                let mut c = p.form(s.clause, None, &mut cu);
                p.plain = false;
                if c.len() > 2000 {
                    let mut end = 2000;
                    while !c.is_char_boundary(end) {
                        end -= 1;
                    }
                    c.truncate(end);
                    c.push_str(" ...");
                }
                let vs: Vec<String> = s.vars.iter().map(|v| format!("X{}", v)).collect();
                p.recs[r].comment = Some(format!("the clause ! [{}] : {}, at its epsilon terms", vs.join(","), c));
            }
            step_rec.push(r);
        }
        *step_rec.last().expect("a proof has a last step")
    };

    // the records the root depends on, each after its parents and after the
    // records that introduce the symbols it mentions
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
            if let Some(&c) = p.choice.get(&k) {
                if c != r {
                    v.push(c);
                }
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
        for d in before(&p, r).into_iter().rev() {
            if state[d] == 0 {
                stack.push((d, false));
            }
        }
    }
    let mut names: Vec<String> = vec![String::new(); n];
    let mut count = 0;
    for &r in &order {
        names[r] = match &p.recs[r].name {
            Some(s) => s.clone(),
            None => {
                count += 1;
                format!("{}{}", rname, count)
            }
        };
    }
    println!("% SZS output start Proof for {}", name);
    for &r in &order {
        let rec = &p.recs[r];
        let source = match &rec.source {
            Source::Fixed(s) => s.clone(),
            Source::Inference(rule, info) => {
                let ps: Vec<&str> = rec.parents.iter().map(|&q| names[q].as_str()).collect();
                format!("inference({},[{}],[{}])", rule, info, ps.join(","))
            }
        };
        if let Some(c) = &rec.comment {
            println!("% {}", c);
        }
        println!("{}({},{},{},{}).", rec.lang, names[r], rec.role, rec.formula, source);
    }
    if !proof.lemmas.is_empty() {
        let lemmas = proof.lemmas.len() - 1;
        let d = proof.derived - 1;
        if d == 0 {
            println!("% The resolution refutation derives no clause before the empty one.");
        } else if lemmas == 0 {
            println!(
                "% The resolution refutation derives {} clauses before the empty one, all expanded within the last step (none would make it shorter as a step of its own).",
                d
            );
        } else if lemmas == d {
            println!(
                "% The resolution refutation derives {} clauses before the empty one: each is a step, at epsilon terms of its own.",
                d
            );
        } else {
            println!(
                "% The resolution refutation derives {} clauses before the empty one: {} are steps, at epsilon terms of their own, and the others are expanded within the steps that use them.",
                d, lemmas
            );
        }
        println!(
            "% The steps use {} of the {} input formulas and {} critical instances.",
            proof.inputs.len(),
            inputs.len(),
            proof.core.len()
        );
        println!(
            "% Each step follows propositionally from what it cites, checked by reverse unit propagation ({} clauses, {} lemmas in all).",
            proof.clauses,
            proof.checked.unwrap_or(0)
        );
        println!("% SZS output end Proof for {}", name);
        return;
    }
    println!(
        "% The refutation uses {} of the {} input formulas and {} of the {} critical instances generated.",
        proof.inputs.len(),
        inputs.len(),
        proof.core.len(),
        proof.total_instances
    );
    match proof.checked {
        Some(l) => println!(
            "% The last step is a propositional refutation of {} clauses, checked by reverse unit propagation ({} lemmas).",
            proof.clauses, l
        ),
        None => println!("% The last step is a propositional refutation reported by the SAT solver, not independently checked."),
    }
    println!("% SZS output end Proof for {}", name);
}
