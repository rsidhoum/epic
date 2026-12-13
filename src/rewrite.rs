//! Rewriting by unit equations, for native equality.

use crate::clausify::Lit;
use crate::index::pdtree::PDTree;
use crate::order::{SATURATED, term_gt};
use crate::store::{Store, SymId, TermId, TermNode};
use crate::subsume::match_term;
use crate::under::vars_of;
use rustc_hash::{FxHashMap, FxHashSet};

/// A clause or fact, at the values of its variables.
pub type Premise = (u32, Box<[TermId]>);

/// A unit equation as a rewrite rule.
struct Rule {
    /// The clause or fact it is, and its number of variables.
    id: u32,
    nvars: u32,
    from: TermId,
    to: TermId,
    /// Is `from` the larger side, at all instances?
    oriented: bool,
    /// Does `to` define `from`?
    definition: bool,
}

#[derive(Default)]
pub struct Rewriter {
    rules: Vec<Rule>,
    index: FxHashMap<SymId, PDTree>,
    /// Per term, the number of rules for which it is known to be
    /// irreducible, plus one.
    irreducible: Vec<u32>,
    bind: Vec<Option<TermId>>,
    trail: Vec<u32>,
    /// Rewrite steps made.
    pub steps: usize,
    /// The steps left to definitions, which need not make a term smaller.
    pub fuel: usize,
}

impl Rewriter {
    /// Rewrite `from` to `to` from now on, where that makes a term smaller:
    /// is the rule oriented? `None` if it never does.
    pub fn add(&mut self, st: &Store, id: u32, nvars: u32, from: TermId, to: TermId) -> Option<bool> {
        let f = head(st, from)?;
        let oriented = term_gt(st, from, to);
        if !oriented {
            let (mut vl, mut vr) = (Vec::new(), Vec::new());
            vars_of(st, from, &mut vl);
            vars_of(st, to, &mut vr);
            if term_gt(st, to, from) || vr.iter().any(|v| !vl.contains(v)) {
                return None;
            }
        }
        self.insert(st, f, Rule { id, nvars, from, to, oriented, definition: false });
        Some(oriented)
    }

    /// Rewrite `from` to `to`, its definition, from now on.
    pub fn add_definition(&mut self, st: &Store, id: u32, nvars: u32, from: TermId, to: TermId) {
        if let Some(f) = head(st, from) {
            self.insert(st, f, Rule { id, nvars, from, to, oriented: true, definition: true });
        }
    }

    fn insert(&mut self, st: &Store, f: SymId, rule: Rule) {
        let k = self.rules.len() as u32;
        self.index.entry(f).or_insert_with(PDTree::new).insert(st, st.args(rule.from), k);
        self.rules.push(rule);
    }

    /// Does `pattern` (of a rule with `nvars` variables) match `t`?
    pub fn matches(&mut self, st: &Store, pattern: TermId, nvars: u32, t: TermId) -> bool {
        self.bind.clear();
        self.bind.resize(nvars as usize, None);
        self.trail.clear();
        match_term(st, pattern, t, &mut self.bind, &mut self.trail)
    }

    /// `t` rewritten at its root, and the equation used.
    fn rewrite(&mut self, st: &mut Store, t: TermId, bot: TermId) -> Option<(TermId, Premise)> {
        let f = head(st, t)?;
        let tree = self.index.get_mut(&f)?;
        let rules = &self.rules;
        let mut found = Vec::new();
        let args: Vec<TermId> = st.args(t).to_vec();
        tree.any_generalization(st, &args, &mut |k| {
            if rules[k as usize].oriented {
                found.clear();
            }
            found.push(k);
            rules[k as usize].oriented
        });
        for k in found {
            let Rule { id, nvars, from, to, oriented, definition } = self.rules[k as usize];
            if definition && self.fuel == 0 || !self.matches(st, from, nvars, t) {
                continue;
            }
            self.fuel -= definition as usize;
            let bind = &self.bind;
            let to = st.subst_term(to, &|v| bind[v as usize], &mut FxHashMap::default());
            if oriented || term_gt(st, t, to) {
                return Some((to, (id, self.bind.iter().map(|b| b.unwrap_or(bot)).collect())));
            }
        }
        None
    }

    /// The normal form of `t`, with the equations used in `used`.
    pub fn normal(
        &mut self,
        st: &mut Store,
        t: TermId,
        bot: TermId,
        memo: &mut FxHashMap<TermId, TermId>,
        used: &mut Vec<Premise>,
    ) -> TermId {
        let mark = self.rules.len() as u32 + 1;
        if mark == 1 || st.is_var(t).is_some() || self.irreducible.get(t as usize) == Some(&mark) {
            return t;
        }
        if let Some(&r) = memo.get(&t) {
            return r;
        }
        let TermNode::App(f, args) = st.terms[t as usize].node.clone() else { return t };
        let new: Vec<TermId> = args.iter().map(|&a| self.normal(st, a, bot, memo, used)).collect();
        let s = if new[..] == args[..] { t } else { st.app(f, new) };
        let r = match self.rewrite(st, s, bot) {
            Some((to, premise)) => {
                self.steps += 1;
                if !used.contains(&premise) {
                    used.push(premise);
                }
                self.normal(st, to, bot, memo, used)
            }
            None => s,
        };
        if r == t {
            if self.irreducible.len() <= t as usize {
                self.irreducible.resize(st.terms.len(), 0);
            }
            self.irreducible[t as usize] = mark;
        }
        memo.insert(t, r);
        r
    }
}

pub fn head(st: &Store, t: TermId) -> Option<SymId> {
    match &st.terms[t as usize].node {
        TermNode::Var(_) => None,
        TermNode::App(f, _) => Some(*f),
    }
}

/// Put the larger side of an equation first.
pub fn orient(st: &Store, sides: &mut [TermId]) {
    let key = |t: TermId| (st.terms[t as usize].size, t);
    if term_gt(st, sides[1], sides[0]) || !term_gt(st, sides[0], sides[1]) && key(sides[1]) > key(sides[0]) {
        sides.swap(0, 1);
    }
}

/// The subterms of `t` that are not variables, into `out`.
pub fn subterms(st: &Store, t: TermId, out: &mut Vec<TermId>, seen: &mut FxHashSet<TermId>) {
    if st.is_var(t).is_some() || !seen.insert(t) {
        return;
    }
    out.push(t);
    for &a in st.args(t) {
        subterms(st, a, out, seen);
    }
}

/// `t` with `from` replaced by `to` everywhere.
pub fn replace(
    st: &mut Store,
    t: TermId,
    from: TermId,
    to: TermId,
    memo: &mut FxHashMap<TermId, TermId>,
) -> TermId {
    if t == from {
        return to;
    }
    // a tree no larger than `from` does not hold it, unless both sizes
    // saturated
    let size = st.terms[t as usize].size;
    if size <= st.terms[from as usize].size && size != SATURATED {
        return t;
    }
    if let Some(&r) = memo.get(&t) {
        return r;
    }
    let TermNode::App(f, args) = st.terms[t as usize].node.clone() else { return t };
    let new: Vec<TermId> = args.iter().map(|&a| replace(st, a, from, to, memo)).collect();
    let r = if new[..] == args[..] { t } else { st.app(f, new) };
    memo.insert(t, r);
    r
}

/// Remove duplicate literals; is the clause a tautology?
pub fn tidy(lits: &mut Vec<Lit>) -> bool {
    let mut i = 0;
    while i < lits.len() {
        if lits[..i].contains(&lits[i]) {
            lits.remove(i);
            continue;
        }
        if lits[..i].contains(&(lits[i].0, !lits[i].1)) {
            return true;
        }
        i += 1;
    }
    false
}

/// The closed values of a clause's variables: its own epsilon terms, each
/// with the outer ones in place of their variables.
pub fn closed_values(st: &mut Store, own: &[(u32, TermId)]) -> Vec<TermId> {
    let mut vals: Vec<TermId> = Vec::with_capacity(own.len());
    for &(_, e) in own {
        let t = st.subst_term(e, &|w| vals.get(w as usize).copied(), &mut FxHashMap::default());
        vals.push(t);
    }
    vals
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replace_looks_inside_saturated_sizes() {
        let mut st = Store::new();
        let (a, b, g, f) =
            (st.sym("a", 0, false), st.sym("b", 0, false), st.sym("g", 2, false), st.sym("f", 1, false));
        let (a, b) = (st.app(a, vec![]), st.app(b, vec![]));
        // d = g(d', d') 32 times from a: the sizes of d and f(d) saturate
        let d = (0..32).fold(a, |d, _| st.app(g, vec![d, d]));
        let fd = st.app(f, vec![d]);
        assert_eq!((st.terms[d as usize].size, st.terms[fd as usize].size), (SATURATED, SATURATED));
        let fb = st.app(f, vec![b]);
        assert_eq!(replace(&mut st, fd, d, b, &mut FxHashMap::default()), fb);
    }
}
