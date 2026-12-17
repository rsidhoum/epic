//! The grounding term (`gt=`): the closed term that the SAT problem has in
//! place of the variables of an instance. By default the first constant
//! of the problem (`Refutation::bot`); as with E's --satcheck, it may be
//! the constant most or least frequent in the conjecture or in the whole
//! problem, or a new one. Any closed term gives critical formulas: the
//! choice only changes which instances the SAT problem has to tell apart.
//!
//! With `gts`, each sort that `crate::subsorts` infers has a grounding
//! term of its own, taken in the same way among its constants, and a
//! variable of an instance is grounded with the term of the sort of the
//! place where it stands (`by_sort`). With one term for all, an atom whose
//! argument has another sort than that term meets no atom of the input:
//! the term acts as a new constant there. With a term per sort, the
//! instances meet the constants of each sort, as iProver's subtypes do.
//! Without equality, the problem with these sorts is unsatisfiable
//! exactly when it is without them, and Inst-Gen's argument for one
//! grounding term holds for the sorted problem with a term per sort.

use crate::store::{AtomId, FId, FNode, Store, SymId, SymKind, TermId, TermNode};
use crate::subsorts::Subsorts;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;

/// Which constant grounds the instances.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Grounding {
    /// The first constant of the problem, or a new one if it has none.
    #[default]
    First,
    /// A new constant.
    New,
    /// The constant with the most, or the fewest, occurrences in the
    /// conjecture; on a tie, in the whole problem.
    ConjMax,
    ConjMin,
    /// The constant with the most, or the fewest, occurrences in the
    /// problem.
    Max,
    Min,
}

/// The name that `Grounding::parse` reads.
impl std::fmt::Display for Grounding {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(match self {
            Grounding::First => "first",
            Grounding::New => "new",
            Grounding::ConjMax => "cmax",
            Grounding::ConjMin => "cmin",
            Grounding::Max => "max",
            Grounding::Min => "min",
        })
    }
}

impl Grounding {
    /// Reads `first`, `new`, `cmax`, `cmin`, `max` or `min`.
    pub fn parse(s: &str) -> Option<Grounding> {
        match s {
            "first" => Some(Grounding::First),
            "new" => Some(Grounding::New),
            "cmax" => Some(Grounding::ConjMax),
            "cmin" => Some(Grounding::ConjMin),
            "max" => Some(Grounding::Max),
            "min" => Some(Grounding::Min),
            _ => None,
        }
    }
}

/// The grounding term for the input formulas `forms` (each with its goal
/// mark), if it is not the default one. A constant occurs in a formula
/// as many times as the formula has atoms that contain it. Without a
/// constant in the conjecture, `cmax` and `cmin` keep the default.
pub fn term(st: &mut Store, which: Grounding, forms: &[(FId, bool)]) -> Option<TermId> {
    if which == Grounding::First {
        return None;
    }
    if which == Grounding::New {
        let c = st.sym("epic_bot", 0, false);
        return Some(st.app(c, Vec::new()));
    }
    pick(which, &counts(st, forms))
}

/// The grounding term of each inferred sort (`gts`), as `term` picks it
/// but among the constants of the sort only: its function symbols of
/// arity 0, as `Refutation::bot` is one (the Skolem constants that
/// `Sort::constants` also has are left out). With `first`, or where
/// `cmax` and `cmin` find no constant of the sort in the conjecture, the
/// first constant of the sort made. A sort without a constant takes
/// `bot`, and so does every sort with `new`: a new constant per sort
/// would ground the well-sorted instances just as one does. So the sort
/// of `bot` always takes `bot` itself.
pub fn by_sort(
    st: &mut Store,
    which: Grounding,
    forms: &[(FId, bool)],
    sorts: &Subsorts,
    bot: TermId,
) -> Vec<TermId> {
    if which == Grounding::New {
        return vec![bot; sorts.count()];
    }
    // the counts of the constants, by sort
    let mut counted: Vec<Vec<(TermId, u32, u32)>> = vec![Vec::new(); sorts.count()];
    if which != Grounding::First {
        for x in counts(st, forms) {
            if let Some(s) = sorts.of_term(st, x.0) {
                counted[s as usize].push(x);
            }
        }
    }
    let mut out = Vec::with_capacity(sorts.count());
    for (sort, counted) in sorts.sorts.iter().zip(&counted) {
        let picked = pick(which, counted).or_else(|| {
            let is_func = |c: &SymId| st.syms[*c as usize].kind == SymKind::Func;
            let own: Vec<SymId> = sort.constants.iter().copied().filter(is_func).collect();
            own.into_iter().map(|c| st.app(c, Vec::new())).min()
        });
        out.push(picked.unwrap_or(bot));
    }
    out
}

/// Per constant of `forms`: its occurrences in the goal, and in all.
fn counts(st: &Store, forms: &[(FId, bool)]) -> Vec<(TermId, u32, u32)> {
    let mut counts: FxHashMap<TermId, (u32, u32)> = FxHashMap::default();
    for &(f, goal) in forms {
        let mut atoms = Vec::new();
        atoms_of(st, f, &mut FxHashSet::default(), &mut atoms);
        for a in atoms {
            let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
            for &t in st.atoms[a as usize].args.iter() {
                constants(st, t, &mut seen, &mut found);
            }
            for c in found {
                let n = counts.entry(c).or_default();
                n.0 += goal as u32;
                n.1 += 1;
            }
        }
    }
    counts.into_iter().map(|(c, (g, n))| (c, g, n)).collect()
}

/// The constant that `which` takes among `counts` (see `counts`); on a
/// tie, the first constant made.
fn pick(which: Grounding, counts: &[(TermId, u32, u32)]) -> Option<TermId> {
    let in_goal = counts.iter().filter(|x| x.1 > 0);
    let pick = match which {
        Grounding::ConjMax => in_goal.max_by_key(|x| (x.1, x.2, Reverse(x.0))),
        Grounding::ConjMin => in_goal.min_by_key(|x| (x.1, x.2, x.0)),
        Grounding::Max => counts.iter().max_by_key(|x| (x.2, Reverse(x.0))),
        Grounding::Min => counts.iter().min_by_key(|x| (x.2, x.0)),
        Grounding::First | Grounding::New => None,
    };
    pick.map(|x| x.0)
}

/// The atoms of a formula, each once.
pub(super) fn atoms_of(st: &Store, f: FId, seen: &mut FxHashSet<FId>, out: &mut Vec<AtomId>) {
    if !seen.insert(f) {
        return;
    }
    match &st.forms[f as usize] {
        FNode::True | FNode::False => {}
        FNode::Atom(a) => out.push(*a),
        FNode::Not(a) => atoms_of(st, *a, seen, out),
        FNode::And(xs) | FNode::Or(xs) => xs.iter().for_each(|&x| atoms_of(st, x, seen, out)),
        FNode::Imp(a, b) | FNode::Iff(a, b) => {
            atoms_of(st, *a, seen, out);
            atoms_of(st, *b, seen, out);
        }
    }
}

/// The constants of a term, the arguments of its epsilon terms included;
/// `seen` holds the subterms already walked.
fn constants(st: &Store, t: TermId, seen: &mut FxHashSet<TermId>, out: &mut Vec<TermId>) {
    if !seen.insert(t) {
        return;
    }
    if let TermNode::App(f, xs) = &st.terms[t as usize].node {
        if xs.is_empty() && st.syms[*f as usize].kind == SymKind::Func {
            out.push(t);
        }
        xs.iter().for_each(|&x| constants(st, x, seen, out));
    }
}
