//! Hints (`--hints FILE`), as E's watch list: clauses that the search may
//! aim at. A clause of the search that subsumes a hint not met yet is in
//! the class `hint` of the queues, so that a plan can give it first
//! (`eres:q=1age/4hint.w`); once a given clause subsumes a hint, the hint
//! is met and makes no other clause a hint clause. Hints are never inputs
//! nor premises: a proof is made of the same inferences, found in another
//! order.

use super::subsume::subsumes_lits;
use super::{MAX_CLAUSES, clause_weight, numbered};
use crate::clausify::{Lit, distribute};
use crate::store::{Store, TermId};
use crate::subsume::{clause_mask, features};
use crate::tptp::Statement;
use crate::translate::lift;
use crate::under::{MAX_SIZE, tree_size};
use rustc_hash::FxHashMap;

/// A hint in clausal form, with what the prefilters of subsumption need.
struct Hint {
    lits: Box<[Lit]>,
    weight: u32,
    mask: u64,
    fv: [u8; 32],
    /// A given clause subsumed it.
    met: bool,
}

/// The hints, and the scratch space of the matching.
#[derive(Default)]
pub(super) struct Hints {
    list: Vec<Hint>,
    bind: Vec<Option<TermId>>,
    trail: Vec<u32>,
    cands: Vec<(u64, u8)>,
    steps: usize,
}

impl Hints {
    /// The clauses of the formulas `hints`, lifted and put in clausal form
    /// as the input formulas are. A formula that cannot be read so is left
    /// out; so is a clause too large for the search.
    pub fn new(st: &mut Store, hints: &[Statement]) -> Hints {
        let mut me = Hints::default();
        for s in hints {
            let Ok(lifted) = lift(st, std::slice::from_ref(s), None) else { continue };
            for l in &lifted {
                // the lifted variables, as 0..k
                let map: FxHashMap<u32, TermId> =
                    l.gvars.iter().enumerate().map(|(k, &(v, _))| (v, st.var(k as u32))).collect();
                let env = |v: u32| map.get(&v).copied();
                let f = st.subst_form(l.lifted, &env, &mut FxHashMap::default(), &mut FxHashMap::default());
                for lits in distribute(st, f, true, MAX_CLAUSES).unwrap_or_default() {
                    if lits.is_empty() || tree_size(st, &lits) > MAX_SIZE {
                        continue;
                    }
                    let (lits, _) = numbered(st, &lits);
                    let (weight, mask, fv) =
                        (clause_weight(st, &lits), clause_mask(st, &lits), features(st, &lits));
                    me.list.push(Hint { lits: lits.into_boxed_slice(), weight, mask, fv, met: false });
                }
            }
        }
        me
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    /// Does the clause `lits` (over the variables `0..nvars`, of weight
    /// `weight`, mask `mask` and features `fv`) subsume a hint not met yet?
    pub fn aims(
        &mut self,
        st: &Store,
        lits: &[Lit],
        nvars: u32,
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
    ) -> bool {
        self.subsumed(st, (lits, nvars, weight, mask, fv), false) > 0
    }

    /// The clause, given, meets the hints not met yet that it subsumes:
    /// their number.
    pub fn meet(
        &mut self,
        st: &Store,
        lits: &[Lit],
        nvars: u32,
        weight: u32,
        mask: u64,
        fv: &[u8; 32],
    ) -> usize {
        self.subsumed(st, (lits, nvars, weight, mask, fv), true)
    }

    /// The hints not met yet that the clause subsumes, at most one unless
    /// `meet`, and with `meet` they are met.
    fn subsumed(&mut self, st: &Store, c: (&[Lit], u32, u32, u64, &[u8; 32]), meet: bool) -> usize {
        let (lits, nvars, weight, mask, fv) = c;
        let Hints { list, bind, trail, cands, steps } = self;
        let mut n = 0;
        for h in list.iter_mut().filter(|h| !h.met) {
            // the prefilters of forward subsumption
            if weight > h.weight
                || lits.len() > h.lits.len()
                || mask & !h.mask != 0
                || fv.iter().zip(h.fv.iter()).any(|(x, y)| x > y)
            {
                continue;
            }
            if subsumes_lits(st, lits, nvars, &h.lits, bind, trail, cands, steps) {
                n += 1;
                if !meet {
                    break;
                }
                h.met = true;
            }
        }
        n
    }
}
