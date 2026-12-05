//! Translation of parsed statements into closed, quantifier-free epsilon
//! formulas (the refutation set).
//!
//!   exists x. A  |->  A'[x := eps x. A']
//!   forall x. A  |->  A'[x := eps x. ~A']
//!
//! Bodies are translated inside-out. The polarity of each quantifier in the
//! refutation set is tracked: an existential in positive position (or a
//! universal in negative position) has existential force, and its epsilon
//! term behaves like a Skolem term that never needs critical instances.

use crate::store::{FId, Store, TermId};
use crate::tptp::{PForm, PTerm, Role, Statement};

pub struct Input {
    pub role: Role,
    pub form: FId,
    /// The statements it translates: one, or every conjecture.
    pub sources: Vec<usize>,
    /// The epsilon types whose choice axioms the translation relies on:
    /// those of quantifiers of existential force (or of both forces, under
    /// an equivalence). A quantifier of universal force only instantiates.
    pub choice: Vec<u32>,
}

/// An input formula as clauses see it.
pub struct Lifted {
    /// The formula of the refutation set, as `translate` makes it.
    pub orig: FId,
    /// The same formula, where the variables of quantifiers of universal
    /// force stay free and every equivalence is expanded into copies of one
    /// polarity each.
    pub lifted: FId,
    /// Those free variables, outer ones first, each with the epsilon term it
    /// stands for in `orig` (in which outer variables are free).
    pub gvars: Vec<(u32, TermId)>,
    /// From the conjecture or a negated conjecture: the set of support.
    pub goal: bool,
}

pub struct Translator<'a> {
    pub st: &'a mut Store,
    scope: Vec<(String, u32)>,
    next_var: u32,
    /// Types translated with existential force so far (see `Input::choice`).
    choice: Vec<u32>,
}

/// Polarity in the refutation set: 1 asserted, -1 denied, 0 both.
type Pol = i8;

impl<'a> Translator<'a> {
    pub fn new(st: &'a mut Store) -> Self {
        // binder variables live far away from the canonical X0..Xn
        Translator { st, scope: Vec::new(), next_var: 1 << 20, choice: Vec::new() }
    }

    fn fresh(&mut self, name: &str) -> u32 {
        let v = self.next_var;
        self.next_var += 1;
        self.scope.push((name.to_string(), v));
        v
    }

    fn term(&mut self, t: &PTerm) -> Result<TermId, String> {
        match t {
            PTerm::Var(name) => match self.scope.iter().rev().find(|(n, _)| n == name) {
                Some(&(_, v)) => Ok(self.st.var(v)),
                None => Err(format!("unbound variable {}", name)),
            },
            PTerm::App(f, args) => {
                let mut a = Vec::with_capacity(args.len());
                for x in args {
                    a.push(self.term(x)?);
                }
                let s = self.st.sym(f, a.len() as u32, false);
                Ok(self.st.app(s, a))
            }
            PTerm::Eps(x, body) => {
                let v = self.fresh(x);
                let b = self.form(body, 0);
                self.scope.pop();
                // a raw epsilon term may need instances, and it stands for
                // its type by the choice axiom
                let e = self.st.epsilon(v, b?, true);
                self.choice.extend(self.st.eps_type(e));
                Ok(e)
            }
        }
    }

    fn form(&mut self, f: &PForm, pol: Pol) -> Result<FId, String> {
        Ok(match f {
            PForm::True => Store::TRUE,
            PForm::False => Store::FALSE,
            PForm::Atom(p, args) => {
                let mut a = Vec::with_capacity(args.len());
                for x in args {
                    a.push(self.term(x)?);
                }
                let s = self.st.sym(p, a.len() as u32, true);
                let atom = self.st.atom(s, a);
                self.st.f_atom(atom)
            }
            // an ordinary predicate: `main` adds the equality axioms
            PForm::Eq(a, b) => {
                let x = self.term(a)?;
                let y = self.term(b)?;
                let s = self.st.sym("=", 2, true);
                let atom = self.st.atom(s, vec![x, y]);
                self.st.f_atom(atom)
            }
            PForm::Not(a) => {
                let x = self.form(a, -pol)?;
                self.st.f_not(x)
            }
            PForm::And(xs) | PForm::Or(xs) => {
                let mut ys = Vec::with_capacity(xs.len());
                for x in xs {
                    ys.push(self.form(x, pol)?);
                }
                if matches!(f, PForm::And(_)) {
                    self.st.f_and(ys)
                } else {
                    self.st.f_or(ys)
                }
            }
            PForm::Imp(a, b) => {
                let x = self.form(a, -pol)?;
                let y = self.form(b, pol)?;
                self.st.f_imp(x, y)
            }
            PForm::Iff(a, b) => {
                let x = self.form(a, 0)?;
                let y = self.form(b, 0)?;
                self.st.f_iff(x, y)
            }
            PForm::Forall(vars, body) | PForm::Exists(vars, body) => {
                let exists = matches!(f, PForm::Exists(..));
                let ids: Vec<u32> = vars.iter().map(|v| self.fresh(v)).collect();
                let b = self.form(body, pol);
                for _ in &ids {
                    self.scope.pop();
                }
                let mut b = b?;
                // universal force: forall asserted, or exists denied; under
                // an equivalence a quantifier has both forces
                let gamma = pol == 0 || (exists == (pol < 0));
                let delta = pol == 0 || (exists == (pol > 0));
                for &v in ids.iter().rev() {
                    let eb = if exists { b } else { self.st.f_not(b) };
                    let e = self.st.epsilon(v, eb, gamma);
                    if delta {
                        self.choice.extend(self.st.eps_type(e));
                    }
                    b = self.st.subst1(b, v, e);
                }
                b
            }
        })
    }
}

impl<'a> Translator<'a> {
    /// `(orig, lifted, gvars)` of `f` (see `Lifted`), where `opol` is the
    /// polarity used for the original translation (0 under an equivalence)
    /// and `lpol` the definite polarity of this copy.
    fn lift(&mut self, f: &PForm, opol: Pol, lpol: Pol) -> Result<(FId, FId, Vec<(u32, TermId)>), String> {
        Ok(match f {
            PForm::True => (Store::TRUE, Store::TRUE, Vec::new()),
            PForm::False => (Store::FALSE, Store::FALSE, Vec::new()),
            PForm::Atom(..) | PForm::Eq(..) => {
                let x = self.form(f, opol)?;
                (x, x, Vec::new())
            }
            PForm::Not(a) => {
                let (o, l, g) = self.lift(a, -opol, -lpol)?;
                (self.st.f_not(o), self.st.f_not(l), g)
            }
            PForm::And(xs) | PForm::Or(xs) => {
                let (mut os, mut ls, mut gs) = (Vec::new(), Vec::new(), Vec::new());
                for x in xs {
                    let (o, l, g) = self.lift(x, opol, lpol)?;
                    os.push(o);
                    ls.push(l);
                    gs.extend(g);
                }
                if matches!(f, PForm::And(_)) {
                    (self.st.f_and(os), self.st.f_and(ls), gs)
                } else {
                    (self.st.f_or(os), self.st.f_or(ls), gs)
                }
            }
            PForm::Imp(a, b) => {
                let (ao, al, mut g) = self.lift(a, -opol, -lpol)?;
                let (bo, bl, bg) = self.lift(b, opol, lpol)?;
                g.extend(bg);
                (self.st.f_imp(ao, bo), self.st.f_imp(al, bl), g)
            }
            PForm::Iff(a, b) => {
                let (ao, am, mut g) = self.lift(a, 0, -1)?;
                let (_, ap, g2) = self.lift(a, 0, 1)?;
                let (bo, bm, g3) = self.lift(b, 0, -1)?;
                let (_, bp, g4) = self.lift(b, 0, 1)?;
                g.extend(g2);
                g.extend(g3);
                g.extend(g4);
                let l = if lpol > 0 {
                    // (a => b) & (b => a)
                    let x = self.st.f_imp(am, bp);
                    let y = self.st.f_imp(bm, ap);
                    self.st.f_and(vec![x, y])
                } else {
                    // (a & b) | (~a & ~b), denied
                    let x = self.st.f_and(vec![am, bm]);
                    let (na, nb) = (self.st.f_not(ap), self.st.f_not(bp));
                    let y = self.st.f_and(vec![na, nb]);
                    self.st.f_or(vec![x, y])
                };
                (self.st.f_iff(ao, bo), l, g)
            }
            PForm::Forall(vars, body) | PForm::Exists(vars, body) => {
                let exists = matches!(f, PForm::Exists(..));
                let ids: Vec<u32> = vars.iter().map(|v| self.fresh(v)).collect();
                let r = self.lift(body, opol, lpol);
                for _ in &ids {
                    self.scope.pop();
                }
                let (mut bo, mut bl, mut g) = r?;
                // the same epsilon terms as `form`
                let gamma = opol == 0 || (exists == (opol < 0));
                // universal force in this copy: the variable stays free
                let universal = exists == (lpol < 0);
                let mut mine = Vec::new();
                for &v in ids.iter().rev() {
                    let eb = if exists { bo } else { self.st.f_not(bo) };
                    let e = self.st.epsilon(v, eb, gamma);
                    bo = self.st.subst1(bo, v, e);
                    if universal {
                        mine.push((v, e));
                    } else {
                        bl = self.st.subst1(bl, v, e);
                        let env = move |w: u32| if w == v { Some(e) } else { None };
                        let mut memo = rustc_hash::FxHashMap::default();
                        for (_, t) in g.iter_mut() {
                            *t = self.st.subst_term(*t, &env, &mut memo);
                        }
                    }
                }
                mine.reverse();
                mine.extend(g);
                (bo, bl, mine)
            }
        })
    }
}

/// The refutation set as clauses see it, in the order of `translate`.
pub fn lift(st: &mut Store, statements: &[Statement]) -> Result<Vec<Lifted>, String> {
    let mut out = Vec::new();
    let mut tr = Translator::new(st);
    let mut conjectures: Vec<(FId, FId, Vec<(u32, TermId)>)> = Vec::new();
    for s in statements {
        let mut fv = Vec::new();
        free_vars(&s.form, &mut Vec::new(), &mut fv);
        let closed = if fv.is_empty() { s.form.clone() } else { PForm::Forall(fv, Box::new(s.form.clone())) };
        if s.role == Role::Conjecture {
            conjectures.push(tr.lift(&closed, -1, -1)?);
        } else {
            let (orig, lifted, gvars) = tr.lift(&closed, 1, 1)?;
            out.push(Lifted { orig, lifted, gvars, goal: s.role == Role::NegatedConjecture });
        }
    }
    if !conjectures.is_empty() {
        let all = tr.st.f_and(conjectures.iter().map(|c| c.0).collect());
        let orig = tr.st.f_not(all);
        let all = tr.st.f_and(conjectures.iter().map(|c| c.1).collect());
        let lifted = tr.st.f_not(all);
        let gvars = conjectures.into_iter().flat_map(|c| c.2).collect();
        out.push(Lifted { orig, lifted, gvars, goal: true });
    }
    Ok(out)
}

fn has_eps_term(t: &PTerm) -> bool {
    match t {
        PTerm::Var(_) => false,
        PTerm::App(_, args) => args.iter().any(has_eps_term),
        PTerm::Eps(..) => true,
    }
}

pub fn has_eps(f: &PForm) -> bool {
    match f {
        PForm::True | PForm::False => false,
        PForm::Atom(_, args) => args.iter().any(has_eps_term),
        PForm::Eq(a, b) => has_eps_term(a) || has_eps_term(b),
        PForm::Not(a) => has_eps(a),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().any(has_eps),
        PForm::Imp(a, b) | PForm::Iff(a, b) => has_eps(a) || has_eps(b),
        PForm::Forall(_, b) | PForm::Exists(_, b) => has_eps(b),
    }
}

fn free_vars_term(t: &PTerm, bound: &mut Vec<String>, out: &mut Vec<String>) {
    match t {
        PTerm::Var(v) => {
            if !bound.contains(v) && !out.contains(v) {
                out.push(v.clone());
            }
        }
        PTerm::App(_, args) => args.iter().for_each(|a| free_vars_term(a, bound, out)),
        PTerm::Eps(x, body) => {
            bound.push(x.clone());
            free_vars(body, bound, out);
            bound.pop();
        }
    }
}

fn free_vars(f: &PForm, bound: &mut Vec<String>, out: &mut Vec<String>) {
    match f {
        PForm::True | PForm::False => {}
        PForm::Atom(_, args) => args.iter().for_each(|a| free_vars_term(a, bound, out)),
        PForm::Eq(a, b) => {
            free_vars_term(a, bound, out);
            free_vars_term(b, bound, out);
        }
        PForm::Not(a) => free_vars(a, bound, out),
        PForm::And(xs) | PForm::Or(xs) => xs.iter().for_each(|x| free_vars(x, bound, out)),
        PForm::Imp(a, b) | PForm::Iff(a, b) => {
            free_vars(a, bound, out);
            free_vars(b, bound, out);
        }
        PForm::Forall(vs, b) | PForm::Exists(vs, b) => {
            let n = bound.len();
            bound.extend(vs.iter().cloned());
            free_vars(b, bound, out);
            bound.truncate(n);
        }
    }
}

fn sorted(mut v: Vec<u32>) -> Vec<u32> {
    v.sort_unstable();
    v.dedup();
    v
}

/// Translate the statements into the refutation set. Free variables are
/// universally closed (this is the meaning of CNF clauses).
pub fn translate(st: &mut Store, statements: &[Statement]) -> Result<(Vec<Input>, bool), String> {
    let mut inputs = Vec::new();
    let mut has_conjecture = false;
    // epsilon terms in the input are identified as in the epsilon calculus,
    // which needs one parameter per occurrence (see `store`)
    st.per_occurrence = statements.iter().any(|s| has_eps(&s.form));
    let mut tr = Translator::new(st);
    let mut conjectures: Vec<(usize, FId)> = Vec::new();
    let mut conj_choice = Vec::new();
    for (i, s) in statements.iter().enumerate() {
        let mut fv = Vec::new();
        free_vars(&s.form, &mut Vec::new(), &mut fv);
        let closed = if fv.is_empty() { s.form.clone() } else { PForm::Forall(fv, Box::new(s.form.clone())) };
        tr.choice.clear();
        if s.role == Role::Conjecture {
            has_conjecture = true;
            let f = tr.form(&closed, -1).map_err(|e| format!("{}: {}", s.name, e))?;
            conjectures.push((i, f));
            conj_choice.append(&mut tr.choice);
        } else {
            let form = tr.form(&closed, 1).map_err(|e| format!("{}: {}", s.name, e))?;
            debug_assert!(tr.st.form_is_ground(form));
            let choice = sorted(std::mem::take(&mut tr.choice));
            inputs.push(Input { role: s.role, form, sources: vec![i], choice });
        }
    }
    // several conjectures are proved together: refute the negation of their conjunction
    if !conjectures.is_empty() {
        let all = tr.st.f_and(conjectures.iter().map(|c| c.1).collect());
        let form = tr.st.f_not(all);
        let sources = conjectures.iter().map(|c| c.0).collect();
        inputs.push(Input { role: Role::Conjecture, form, sources, choice: sorted(conj_choice) });
    }
    Ok((inputs, has_conjecture))
}
