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

use crate::hol::Sorts;
use crate::store::{FId, Store, TermId};
use crate::tptp::{PForm, PTerm, Role, Statement, free_vars, has_eps};

#[derive(Clone)]
pub struct Input {
    pub role: Role,
    pub form: FId,
    /// The statements it translates: one, or every conjecture.
    pub sources: Vec<usize>,
    /// The epsilon types whose choice axioms the translation relies on:
    /// those of quantifiers of existential force (or of both forces, under
    /// an equivalence). A quantifier of universal force only instantiates.
    pub choice: Vec<u32>,
    /// If the formula is the schema of an epsilon term of the input
    /// (`crate::raw`): the (epsilon term, witness) whose critical formula
    /// it is. It is then no assumption: a refutation has it as a critical
    /// formula.
    pub critical: Option<(TermId, TermId)>,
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
}

pub struct Translator<'a> {
    pub st: &'a mut Store,
    /// The types of the variables of a higher-order problem.
    sorts: Option<&'a Sorts>,
    scope: Vec<(String, u32)>,
    next_var: u32,
    /// Types translated with existential force so far (see `Input::choice`).
    choice: Vec<u32>,
    /// If kept, the quantifiers translated so far (see `Record`).
    record: Option<Vec<Record>>,
}

/// A quantifier of a translated formula: the name of its variable, the id
/// of that variable, and its epsilon term, in which the variables of the
/// quantifiers around it are free (`crate::formulas` takes it at values).
pub type Record = (String, u32, TermId);

/// `Lifted::orig`, `lifted` and `gvars`.
type LiftedForm = (FId, FId, Vec<(u32, TermId)>);

/// Polarity in the refutation set: 1 asserted, -1 denied, 0 both.
type Pol = i8;

impl<'a> Translator<'a> {
    pub fn new(st: &'a mut Store, sorts: Option<&'a Sorts>) -> Self {
        // binder variables live far away from the canonical X0..Xn
        Translator { st, sorts, scope: Vec::new(), next_var: 1 << 20, choice: Vec::new(), record: None }
    }

    /// The sort of a variable (see `EpsType`).
    fn sort(&self, name: &str) -> u32 {
        self.sorts.and_then(|s| s.vars.get(name)).map_or(0, |&ty| ty + 1)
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
                let k = self.st.eps_type(e).expect("an epsilon term");
                self.st.types[k as usize].written = true;
                self.choice.push(k);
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
            // a predicate: `Problem::new` adds the equality axioms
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
                if matches!(f, PForm::And(_)) { self.st.f_and(ys) } else { self.st.f_or(ys) }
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
                for (&v, name) in ids.iter().zip(vars).rev() {
                    let eb = if exists { b } else { self.st.f_not(b) };
                    let sort = self.sort(name);
                    let e = self.st.epsilon_sorted(v, eb, gamma, sort);
                    if delta {
                        self.choice.extend(self.st.eps_type(e));
                    }
                    if let Some(r) = &mut self.record {
                        r.push((name.clone(), v, e));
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
    fn lift(&mut self, f: &PForm, opol: Pol, lpol: Pol) -> Result<LiftedForm, String> {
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
                for (&v, name) in ids.iter().zip(vars).rev() {
                    let eb = if exists { bo } else { self.st.f_not(bo) };
                    let sort = self.sort(name);
                    let e = self.st.epsilon_sorted(v, eb, gamma, sort);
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
pub fn lift(st: &mut Store, statements: &[Statement], sorts: Option<&Sorts>) -> Result<Vec<Lifted>, String> {
    let mut out = Vec::new();
    let mut tr = Translator::new(st, sorts);
    let mut conjectures: Vec<LiftedForm> = Vec::new();
    for s in statements {
        let mut fv = Vec::new();
        free_vars(&s.form, &mut Vec::new(), &mut fv);
        let closed = if fv.is_empty() { s.form.clone() } else { PForm::Forall(fv, Box::new(s.form.clone())) };
        if s.role == Role::Conjecture {
            conjectures.push(tr.lift(&closed, -1, -1)?);
        } else {
            let (orig, lifted, gvars) = tr.lift(&closed, 1, 1)?;
            out.push(Lifted { orig, lifted, gvars });
        }
    }
    if !conjectures.is_empty() {
        let all = tr.st.f_and(conjectures.iter().map(|c| c.0).collect());
        let orig = tr.st.f_not(all);
        let all = tr.st.f_and(conjectures.iter().map(|c| c.1).collect());
        let lifted = tr.st.f_not(all);
        let gvars = conjectures.into_iter().flat_map(|c| c.2).collect();
        out.push(Lifted { orig, lifted, gvars });
    }
    Ok(out)
}

/// The statement, an axiom, without its universal quantifiers: the epsilon
/// terms of its variables, outer ones first (each with the outer variables
/// free), and the rest, with those variables free; with them closed, it is
/// the input formula.
pub fn open(
    st: &mut Store,
    s: &Statement,
    sorts: Option<&Sorts>,
) -> Result<(Vec<(u32, TermId)>, FId), String> {
    let mut tr = Translator::new(st, sorts);
    let (vars, body): (&[String], &PForm) = match &s.form {
        PForm::Forall(vars, body) => (vars, body),
        f => (&[], f),
    };
    let ids: Vec<u32> = vars.iter().map(|v| tr.fresh(v)).collect();
    let open = tr.form(body, 1)?;
    let mut closed = open;
    let mut own = Vec::new();
    for (&v, name) in ids.iter().zip(vars).rev() {
        let neg = tr.st.f_not(closed);
        let sort = tr.sort(name);
        let e = tr.st.epsilon_sorted(v, neg, true, sort);
        closed = tr.st.subst1(closed, v, e);
        own.push((v, e));
    }
    own.reverse();
    Ok((own, open))
}

/// The statement, a conjecture `? [X1..Xk] : B`, without its prefix of
/// existential quantifiers: the epsilon terms of its variables as the
/// conjecture's translation makes them, of universal force, outer ones
/// first (each with the outer variables free), and the rest `B'`, with
/// those variables free. With them closed, `B'` is the formula that the
/// conjecture's input denies.
pub fn open_exists(
    st: &mut Store,
    s: &Statement,
    sorts: Option<&Sorts>,
) -> Result<(Vec<(u32, TermId)>, FId), String> {
    let mut tr = Translator::new(st, sorts);
    let mut vars: Vec<&String> = Vec::new();
    let mut body = &s.form;
    while let PForm::Exists(vs, b) = body {
        vars.extend(vs);
        body = b;
    }
    let ids: Vec<u32> = vars.iter().map(|v| tr.fresh(v)).collect();
    let open = tr.form(body, -1)?;
    let mut closed = open;
    let mut own = Vec::new();
    for (&v, name) in ids.iter().zip(vars).rev() {
        let sort = tr.sort(name);
        let e = tr.st.epsilon_sorted(v, closed, true, sort);
        closed = tr.st.subst1(closed, v, e);
        own.push((v, e));
    }
    own.reverse();
    Ok((own, open))
}

fn sorted(mut v: Vec<u32>) -> Vec<u32> {
    v.sort_unstable();
    v.dedup();
    v
}

/// Translate the statements into the refutation set. Free variables are
/// universally closed (this is the meaning of CNF clauses).
pub fn translate(
    st: &mut Store,
    statements: &[Statement],
    sorts: Option<&Sorts>,
) -> Result<Vec<Input>, String> {
    // epsilon terms in the input are identified as in the epsilon calculus,
    // which needs one parameter per occurrence (see `store`)
    st.per_occurrence = statements.iter().any(|s| has_eps(&s.form));
    Ok(translate_with(st, statements, sorts, false)?.0)
}

/// The same, with the record of every quantifier of the statements, in the
/// order of translation (inner quantifiers first).
pub fn translate_recorded(
    st: &mut Store,
    statements: &[Statement],
) -> Result<(Vec<Input>, Vec<Record>), String> {
    st.per_occurrence = statements.iter().any(|s| has_eps(&s.form));
    translate_with(st, statements, None, true)
}

/// Translate statements added to a problem that `translate` has
/// translated: epsilon terms keep the parameters that the problem gives
/// them, also when no added statement has an epsilon term.
pub fn translate_added(st: &mut Store, statements: &[Statement]) -> Result<Vec<Input>, String> {
    Ok(translate_with(st, statements, None, false)?.0)
}

/// `translate` once the store knows how parameters are counted, and with
/// `record` the records of `translate_recorded`.
fn translate_with(
    st: &mut Store,
    statements: &[Statement],
    sorts: Option<&Sorts>,
    record: bool,
) -> Result<(Vec<Input>, Vec<Record>), String> {
    let mut inputs = Vec::new();
    let mut tr = Translator::new(st, sorts);
    if record {
        tr.record = Some(Vec::new());
    }
    let mut conjectures: Vec<(usize, FId)> = Vec::new();
    let mut conj_choice = Vec::new();
    for (i, s) in statements.iter().enumerate() {
        let mut fv = Vec::new();
        free_vars(&s.form, &mut Vec::new(), &mut fv);
        let closed = if fv.is_empty() { s.form.clone() } else { PForm::Forall(fv, Box::new(s.form.clone())) };
        tr.choice.clear();
        if s.role == Role::Conjecture {
            let f = tr.form(&closed, -1).map_err(|e| format!("{}: {}", s.name, e))?;
            conjectures.push((i, f));
            conj_choice.append(&mut tr.choice);
        } else {
            let form = tr.form(&closed, 1).map_err(|e| format!("{}: {}", s.name, e))?;
            debug_assert!(tr.st.form_is_ground(form));
            let choice = sorted(std::mem::take(&mut tr.choice));
            inputs.push(Input { role: s.role, form, sources: vec![i], choice, critical: None });
        }
    }
    // several conjectures are proved together: refute the negation of their conjunction
    if !conjectures.is_empty() {
        let all = tr.st.f_and(conjectures.iter().map(|c| c.1).collect());
        let form = tr.st.f_not(all);
        let sources = conjectures.iter().map(|c| c.0).collect();
        let choice = sorted(conj_choice);
        inputs.push(Input { role: Role::Conjecture, form, sources, choice, critical: None });
    }
    Ok((inputs, tr.record.unwrap_or_default()))
}
