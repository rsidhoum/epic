//! The clausal form of lifted input formulas, for `eres`.

use crate::store::{AtomId, FId, FNode, Store, SymId, TermId, TermNode};
use crate::translate::Lifted;
use rustc_hash::{FxHashMap, FxHashSet};

/// A literal: an atom and its sign (`true` is positive).
pub type Lit = (AtomId, bool);

/// A clause of the clausal form of a lifted input formula, its variables
/// numbered `0..nvars` in order of occurrence: variable `k` is the lifted
/// variable `vmap[k]` of its input formula.
pub struct InputClause {
    pub lits: Vec<Lit>,
    pub nvars: u32,
    pub vmap: Box<[u32]>,
}

/// The definitions of the atoms `$defN(vars)` that the clausal form
/// introduces: by predicate, the variables and the formula it stands for.
pub type Defs = FxHashMap<SymId, (Box<[u32]>, FId)>;

/// The names made so far, by what they stand for with its variables
/// numbered `0..` in order of occurrence, so that a subformula named again,
/// in this input or another, gets the same name (`eres:nmN`).
#[derive(Default)]
pub struct Shared {
    names: FxHashMap<FId, SymId>,
    /// Names given again.
    pub hits: usize,
}

/// The clauses of the lifted input formulas, with the definitions of the
/// atoms they introduce, numbered from `$def{start}` on; also the number
/// after the last one. A disjunction is named when it would multiply out
/// to more than `above` clauses (`NAME_ABOVE` unless a strategy says).
/// With `shared`, a name already made for the same clauses is used again,
/// and makes no definition clauses: those of its first use stand for
/// every instance.
pub fn clausify_from(
    st: &mut Store,
    inputs: &[Lifted],
    start: usize,
    above: usize,
    mut shared: Option<&mut Shared>,
) -> (Vec<InputClause>, Defs, usize) {
    let mut defs = start;
    let mut all = Vec::new();
    let mut bodies = Defs::default();
    for l in inputs {
        let shared = shared.as_deref_mut();
        let mut cnf = Cnf { st, defs, above, shared, extra: Vec::new(), bodies: &mut bodies };
        let mut cs = cnf.clauses(l.lifted, true);
        cs.extend(std::mem::take(&mut cnf.extra));
        defs = cnf.defs;
        for c in cs {
            // number the variables in order of occurrence
            let mut vars = Vec::new();
            let mut seen = FxHashSet::default();
            for &(a, _) in &c {
                for &t in st.atoms[a as usize].args.clone().iter() {
                    collect_vars(st, t, &mut vars, &mut seen);
                }
            }
            // (substitution is simultaneous: no capture)
            let targets: Vec<TermId> = (0..vars.len() as u32).map(|k| st.var(k)).collect();
            let map: FxHashMap<u32, TermId> =
                vars.iter().zip(targets.iter()).map(|(&v, &t)| (v, t)).collect();
            let env = |v: u32| map.get(&v).copied();
            let mut memo = FxHashMap::default();
            let lits: Vec<Lit> = c.into_iter().map(|(a, s)| (st.subst_atom(a, &env, &mut memo), s)).collect();
            all.push(InputClause { lits, nvars: vars.len() as u32, vmap: vars.into_boxed_slice() });
        }
    }
    (all, bodies, defs)
}

/// `f` with every atom `$defN(args)` replaced by what it stands for.
pub fn expand_defs(st: &mut Store, defs: &Defs, f: FId, memo: &mut FxHashMap<FId, FId>) -> FId {
    if defs.is_empty() {
        return f;
    }
    if let Some(&r) = memo.get(&f) {
        return r;
    }
    let r = match st.forms[f as usize].clone() {
        FNode::True | FNode::False => f,
        FNode::Atom(a) => match defs.get(&st.atoms[a as usize].pred) {
            None => f,
            Some((vars, body)) => {
                let args = st.atoms[a as usize].args.clone();
                let map: FxHashMap<u32, TermId> = vars.iter().copied().zip(args.iter().copied()).collect();
                let env = |v: u32| map.get(&v).copied();
                let inst = st.subst_form(*body, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
                expand_defs(st, defs, inst, memo)
            }
        },
        FNode::Not(a) => {
            let x = expand_defs(st, defs, a, memo);
            st.f_not(x)
        }
        FNode::And(xs) | FNode::Or(xs) => {
            let ys: Vec<FId> = xs.iter().map(|&x| expand_defs(st, defs, x, memo)).collect();
            if matches!(st.forms[f as usize], FNode::And(_)) { st.f_and(ys) } else { st.f_or(ys) }
        }
        FNode::Imp(a, b) => {
            let (x, y) = (expand_defs(st, defs, a, memo), expand_defs(st, defs, b, memo));
            st.f_imp(x, y)
        }
        FNode::Iff(a, b) => {
            let (x, y) = (expand_defs(st, defs, a, memo), expand_defs(st, defs, b, memo));
            st.f_iff(x, y)
        }
    };
    memo.insert(f, r);
    r
}

/// The disjunction of the literals.
pub fn clause_form(st: &mut Store, lits: &[Lit]) -> FId {
    let ls: Vec<FId> = lits
        .iter()
        .map(|&(a, s)| {
            let x = st.f_atom(a);
            if s { x } else { st.f_not(x) }
        })
        .collect();
    st.f_or(ls)
}

/// Clause sets above this size are named by a definition when they would be
/// multiplied out.
pub const NAME_ABOVE: usize = 16;

struct Cnf<'a> {
    st: &'a mut Store,
    defs: usize,
    /// A product of more clauses than this is named.
    above: usize,
    /// The names to use again, if they are shared.
    shared: Option<&'a mut Shared>,
    /// Definition clauses produced on the way.
    extra: Vec<Vec<Lit>>,
    /// What each definition stands for.
    bodies: &'a mut Defs,
}

impl<'a> Cnf<'a> {
    fn clauses(&mut self, f: FId, pos: bool) -> Vec<Vec<Lit>> {
        match self.st.forms[f as usize].clone() {
            FNode::True => {
                if pos {
                    vec![]
                } else {
                    vec![vec![]]
                }
            }
            FNode::False => {
                if pos {
                    vec![vec![]]
                } else {
                    vec![]
                }
            }
            FNode::Atom(a) => vec![vec![(a, pos)]],
            FNode::Not(a) => self.clauses(a, !pos),
            FNode::And(xs) => {
                if pos {
                    xs.iter().flat_map(|&x| self.clauses(x, true)).collect()
                } else {
                    self.product(xs.iter().map(|&x| (x, false)).collect())
                }
            }
            FNode::Or(xs) => {
                if pos {
                    self.product(xs.iter().map(|&x| (x, true)).collect())
                } else {
                    xs.iter().flat_map(|&x| self.clauses(x, false)).collect()
                }
            }
            FNode::Imp(a, b) => {
                if pos {
                    self.product(vec![(a, false), (b, true)])
                } else {
                    let mut v = self.clauses(a, true);
                    v.extend(self.clauses(b, false));
                    v
                }
            }
            FNode::Iff(a, b) => {
                // not produced by `lift`, but harmless
                let (na, nb) = (self.st.f_not(a), self.st.f_not(b));
                let x = self.st.f_or(vec![na, b]);
                let y = self.st.f_or(vec![a, nb]);
                let g = self.st.f_and(vec![x, y]);
                self.clauses(g, pos)
            }
        }
    }

    /// The clauses of a disjunction of the parts (formula, polarity).
    fn product(&mut self, parts: Vec<(FId, bool)>) -> Vec<Vec<Lit>> {
        let mut acc: Vec<Vec<Lit>> = vec![vec![]];
        for (f, pos) in parts {
            let mut cs = self.clauses(f, pos);
            if cs.is_empty() {
                return vec![]; // a true disjunct
            }
            if acc.len() * cs.len() > self.above && cs.len() > 1 {
                cs = vec![vec![self.name(cs)]];
            }
            if acc.len() * cs.len() > self.above && acc.len() > 1 {
                acc = vec![vec![self.name(acc)]];
            }
            let mut next = Vec::with_capacity(acc.len() * cs.len());
            for a in &acc {
                for c in &cs {
                    let mut x = a.clone();
                    x.extend_from_slice(c);
                    next.push(x);
                }
            }
            acc = next;
        }
        acc
    }

    /// A new atom `d(vars)` that implies the conjunction of `cs`.
    fn name(&mut self, cs: Vec<Vec<Lit>>) -> Lit {
        let mut vars = Vec::new();
        let mut seen = FxHashSet::default();
        for c in &cs {
            for &(a, _) in c {
                for &t in self.st.atoms[a as usize].args.clone().iter() {
                    collect_vars(self.st, t, &mut vars, &mut seen);
                }
            }
        }
        let key = self.shared.is_some().then(|| self.key(&cs, &vars));
        if let (Some(key), Some(shared)) = (key, &mut self.shared)
            && let Some(&p) = shared.names.get(&key)
        {
            shared.hits += 1;
            let args: Vec<TermId> = vars.iter().map(|&v| self.st.var(v)).collect();
            return (self.st.atom(p, args), true);
        }
        let p = self.st.sym(&format!("$def{}", self.defs), vars.len() as u32, true);
        if let (Some(key), Some(shared)) = (key, &mut self.shared) {
            shared.names.insert(key, p);
        }
        self.defs += 1;
        let conj: Vec<FId> = cs.iter().map(|c| clause_form(self.st, c)).collect();
        let body = self.st.f_and(conj);
        self.bodies.insert(p, (vars.clone().into_boxed_slice(), body));
        let args: Vec<TermId> = vars.iter().map(|&v| self.st.var(v)).collect();
        let d = self.st.atom(p, args);
        for mut c in cs {
            c.push((d, false));
            self.extra.push(c);
        }
        (d, true)
    }

    /// The conjunction of the clauses `cs`, their variables `vars` numbered
    /// `0..`: two sets of clauses equal up to the names of their variables
    /// have the same.
    fn key(&mut self, cs: &[Vec<Lit>], vars: &[u32]) -> FId {
        let conj: Vec<FId> = cs.iter().map(|c| clause_form(self.st, c)).collect();
        let body = self.st.f_and(conj);
        let targets: Vec<TermId> = (0..vars.len() as u32).map(|k| self.st.var(k)).collect();
        let map: FxHashMap<u32, TermId> = vars.iter().copied().zip(targets).collect();
        let env = |v: u32| map.get(&v).copied();
        self.st.subst_form(body, &env, &mut FxHashMap::default(), &mut FxHashMap::default())
    }
}

fn collect_vars(st: &Store, t: TermId, out: &mut Vec<u32>, seen: &mut FxHashSet<TermId>) {
    if st.is_ground(t) || !seen.insert(t) {
        return;
    }
    match &st.terms[t as usize].node {
        TermNode::Var(v) => {
            if !out.contains(v) {
                out.push(*v)
            }
        }
        TermNode::App(_, args) => {
            for &a in args.iter() {
                collect_vars(st, a, out, seen);
            }
        }
    }
}

/// The clauses of `f` (of `~f` if not `pos`) by distribution, literals as
/// (atom, sign), without tautologies; None if there are more than `max`.
pub fn distribute(st: &Store, f: FId, pos: bool, max: usize) -> Option<Vec<Vec<Lit>>> {
    let mut d = Distribute { st, max, shared: shared_nodes(st, f), memo: FxHashMap::default() };
    d.clauses(f, pos)
}

/// The compound subformulas of `f` that distribution may meet more than
/// once: those under more than one connective (an equivalence counts twice,
/// as it distributes each side twice).
fn shared_nodes(st: &Store, f: FId) -> FxHashSet<FId> {
    let mut parents: FxHashMap<FId, u32> = FxHashMap::default();
    let mut shared = FxHashSet::default();
    let mut todo = vec![f];
    while let Some(g) = todo.pop() {
        let (children, times): (&[FId], u32) = match &st.forms[g as usize] {
            FNode::True | FNode::False | FNode::Atom(_) => (&[], 1),
            FNode::Not(x) => (std::slice::from_ref(x), 1),
            FNode::And(xs) | FNode::Or(xs) => (xs, 1),
            FNode::Imp(a, b) => (&[*a, *b][..], 1),
            FNode::Iff(a, b) => (&[*a, *b][..], 2),
        };
        for &x in children {
            let n = parents.entry(x).or_insert(0);
            *n += times;
            if *n == times {
                todo.push(x);
            }
            if *n > 1 && !matches!(st.forms[x as usize], FNode::True | FNode::False | FNode::Atom(_)) {
                shared.insert(x);
            }
        }
    }
    shared
}

/// Distribution, with the clauses of the shared subformulas remembered
/// (by subformula and polarity): an equivalence made of two implications
/// has each side twice, and nested ones multiply that.
struct Distribute<'a> {
    st: &'a Store,
    max: usize,
    shared: FxHashSet<FId>,
    memo: FxHashMap<(FId, bool), Option<Vec<Vec<Lit>>>>,
}

impl Distribute<'_> {
    fn clauses(&mut self, f: FId, pos: bool) -> Option<Vec<Vec<Lit>>> {
        let remember = self.shared.contains(&f);
        if remember && let Some(r) = self.memo.get(&(f, pos)) {
            return r.clone();
        }
        let r = self.distribute(f, pos);
        if remember {
            self.memo.insert((f, pos), r.clone());
        }
        r
    }

    fn concat(&mut self, xs: &[FId], p: bool) -> Option<Vec<Vec<Lit>>> {
        let mut out = Vec::new();
        for &x in xs {
            out.extend(self.clauses(x, p)?);
            if out.len() > self.max {
                return None;
            }
        }
        Some(out)
    }

    fn product(&mut self, xs: &[(FId, bool)]) -> Option<Vec<Vec<Lit>>> {
        let mut acc: Vec<Vec<Lit>> = vec![Vec::new()];
        for &(x, p) in xs {
            let cs = self.clauses(x, p)?;
            let mut next = Vec::new();
            for a in &acc {
                for c in &cs {
                    let mut d = a.clone();
                    d.extend(c.iter().copied());
                    d.sort_unstable();
                    d.dedup();
                    if d.windows(2).any(|w| w[0].0 == w[1].0) {
                        continue; // a tautology: an atom with both signs
                    }
                    next.push(d);
                    if next.len() > self.max {
                        return None;
                    }
                }
            }
            acc = next;
        }
        Some(acc)
    }

    fn distribute(&mut self, f: FId, pos: bool) -> Option<Vec<Vec<Lit>>> {
        match &self.st.forms[f as usize] {
            FNode::True => Some(if pos { Vec::new() } else { vec![Vec::new()] }),
            FNode::False => Some(if pos { vec![Vec::new()] } else { Vec::new() }),
            FNode::Atom(a) => Some(vec![vec![(*a, pos)]]),
            FNode::Not(x) => self.clauses(*x, !pos),
            FNode::And(xs) => {
                if pos {
                    self.concat(xs, true)
                } else {
                    self.product(&xs.iter().map(|&x| (x, false)).collect::<Vec<_>>())
                }
            }
            FNode::Or(xs) => {
                if pos {
                    self.product(&xs.iter().map(|&x| (x, true)).collect::<Vec<_>>())
                } else {
                    self.concat(xs, false)
                }
            }
            &FNode::Imp(a, b) => {
                if pos {
                    self.product(&[(a, false), (b, true)])
                } else {
                    let mut out = self.clauses(a, true)?;
                    out.extend(self.clauses(b, false)?);
                    (out.len() <= self.max).then_some(out)
                }
            }
            &FNode::Iff(a, b) => {
                let (x, y) = if pos {
                    (self.product(&[(a, false), (b, true)])?, self.product(&[(a, true), (b, false)])?)
                } else {
                    (self.product(&[(a, true), (b, true)])?, self.product(&[(a, false), (b, false)])?)
                };
                let mut out = x;
                out.extend(y);
                (out.len() <= self.max).then_some(out)
            }
        }
    }
}
