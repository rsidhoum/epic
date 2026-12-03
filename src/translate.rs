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
    pub name: String,
    pub role: Role,
    pub form: FId,
}

pub struct Translator<'a> {
    pub st: &'a mut Store,
    scope: Vec<(String, u32)>,
    next_var: u32,
}

/// Polarity in the refutation set: 1 asserted, -1 denied, 0 both.
type Pol = i8;

impl<'a> Translator<'a> {
    pub fn new(st: &'a mut Store) -> Self {
        // binder variables live far away from the canonical X0..Xn
        Translator { st, scope: Vec::new(), next_var: 1 << 20 }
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
                // a raw epsilon term may need instances
                Ok(self.st.epsilon(v, b?, true))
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
            PForm::Eq(..) => return Err("equality is not supported".into()),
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
                for &v in ids.iter().rev() {
                    let eb = if exists { b } else { self.st.f_not(b) };
                    let e = self.st.epsilon(v, eb, gamma);
                    b = self.st.subst1(b, v, e);
                }
                b
            }
        })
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

/// Translate the statements into the refutation set. Free variables are
/// universally closed (this is the meaning of CNF clauses).
pub fn translate(st: &mut Store, statements: &[Statement]) -> Result<(Vec<Input>, bool), String> {
    let mut inputs = Vec::new();
    let mut has_conjecture = false;
    let mut tr = Translator::new(st);
    let mut conjectures: Vec<(String, FId)> = Vec::new();
    for s in statements {
        let mut fv = Vec::new();
        free_vars(&s.form, &mut Vec::new(), &mut fv);
        let closed = if fv.is_empty() { s.form.clone() } else { PForm::Forall(fv, Box::new(s.form.clone())) };
        if s.role == Role::Conjecture {
            has_conjecture = true;
            let f = tr.form(&closed, -1).map_err(|e| format!("{}: {}", s.name, e))?;
            conjectures.push((s.name.clone(), f));
        } else {
            let form = tr.form(&closed, 1).map_err(|e| format!("{}: {}", s.name, e))?;
            debug_assert!(tr.st.form_is_ground(form));
            inputs.push(Input { name: s.name.clone(), role: s.role, form });
        }
    }
    // several conjectures are proved together: refute the negation of their conjunction
    if !conjectures.is_empty() {
        let name = conjectures.iter().map(|c| c.0.as_str()).collect::<Vec<_>>().join("+");
        let all = tr.st.f_and(conjectures.iter().map(|c| c.1).collect());
        let form = tr.st.f_not(all);
        inputs.push(Input { name, role: Role::Conjecture, form });
    }
    Ok((inputs, has_conjecture))
}
