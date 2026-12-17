//! The grounding term (`gt=`): the closed term that the SAT problem has in
//! place of the variables of an instance. By default the first constant
//! of the problem (`Refutation::bot`); as with E's --satcheck, it may be
//! the constant most or least frequent in the conjecture or in the whole
//! problem, or a new one. Any closed term gives critical formulas: the
//! choice only changes which instances the SAT problem has to tell apart.

use crate::store::{AtomId, FId, FNode, Store, SymKind, TermId, TermNode};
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
    // per constant: its occurrences in the goal, and in all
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
    // on a tie, the first constant made
    let counts: Vec<(TermId, u32, u32)> = counts.into_iter().map(|(c, (g, n))| (c, g, n)).collect();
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
