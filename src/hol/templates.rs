//! Lambda terms to try as witnesses, beyond those of the problem.
//!
//! First-order unification finds a witness of a function type among the
//! terms there are. So that there are some, each type of a variable to
//! instantiate gets the lambda terms of a few shapes, over parameters that
//! unification fills in (`Y`, `H`):
//!
//! - always true, always false;
//! - `^ [X] : ~ (H @ X)`, and the conjunction and disjunction of two;
//! - `^ [X1,X2] : X1 = Y`, `^ [X1,X2] : X1 = X2`;
//! - a symbol of the problem, or a parameter, whose arguments are variables
//!   or parameters: `^ [X] : p @ X @ Y`;
//! - a variable applied likewise, `^ [X] : X @ Y`, and one by itself.

use super::encode::Encoder;
use super::term::{C, O, T, Tm, Ty};

/// The most templates in all, for one type, and for one head at a type.
const MAX_ALL: usize = 120;
const MAX_TYPE: usize = 40;
const MAX_HEAD: usize = 6;

/// The types of the variables and of the parameters, and the body.
type Template = (Vec<Ty>, Vec<Ty>, Tm);

/// A template being made.
struct Making {
    tys: Vec<Ty>,
    ptys: Vec<Ty>,
}

impl Making {
    /// The variable number `i`.
    fn var(&self, i: usize) -> Tm {
        Tm::b((self.tys.len() - 1 - i) as u32)
    }

    fn param(&mut self, ty: Ty) -> Tm {
        self.ptys.push(ty);
        Tm::c(C::Param(self.ptys.len() as u32 - 1))
    }

    /// `h` at all the variables.
    fn at_vars(&self, h: Tm) -> Tm {
        Tm::apps(h, (0..self.tys.len()).map(|i| self.var(i)))
    }
}

/// What heads the body of a template.
#[derive(Clone, Copy)]
enum Head {
    Const(C),
    Param,
    Var(usize),
}

impl Encoder {
    pub(super) fn templates(&mut self) -> Vec<Template> {
        let mut out: Vec<Template> = Vec::new();
        let gamma: Vec<Ty> = self.gamma.iter().copied().filter(|&t| self.hol.types.split(t).is_some()).collect();
        // symbols in order of declaration
        let mut consts: Vec<u32> =
            self.info.keys().filter_map(|c| if let C::User(k) = c { Some(*k) } else { None }).collect();
        consts.sort_unstable();
        for ty in gamma {
            let mut mine = Vec::new();
            let (tys, res) = self.hol.types.args(ty);
            let new = || Making { tys: tys.clone(), ptys: Vec::new() };
            let mut add = |m: Making, body: Tm| mine.push((m.tys, m.ptys, body));
            if res == O {
                for c in [C::True, C::False] {
                    add(new(), Tm::c(c));
                }
                for i in 0..tys.len() {
                    for j in i + 1..tys.len() {
                        if tys[i] == tys[j] {
                            let m = new();
                            let b = equal(tys[i], m.var(i), m.var(j));
                            add(m, b);
                        }
                    }
                    if tys[i] != O {
                        let mut m = new();
                        let y = m.param(tys[i]);
                        let b = equal(tys[i], m.var(i), y);
                        add(m, b);
                    }
                }
                let mut m = new();
                let h = m.param(ty);
                let b = Tm::op(C::Not, [m.at_vars(h)]);
                add(m, b);
                for c in [C::And, C::Or] {
                    let mut m = new();
                    let (g, h) = (m.param(ty), m.param(ty));
                    let b = Tm::op(c, [m.at_vars(g), m.at_vars(h)]);
                    add(m, b);
                }
            }
            for i in 0..tys.len() {
                self.headed(Head::Var(i), tys[i], &tys, res, &mut mine);
            }
            for &k in &consts {
                let c = C::User(k);
                let tc = self.info[&c].ty;
                self.headed(Head::Const(c), tc, &tys, res, &mut mine);
            }
            for d in self.delta.clone() {
                self.headed(Head::Param, d, &tys, res, &mut mine);
            }
            mine.truncate(MAX_TYPE);
            out.extend(mine);
        }
        out.truncate(MAX_ALL);
        out
    }

    /// The templates over variables of types `tys` with head `head`, of type
    /// `th`, and value of type `res`.
    fn headed(&self, head: Head, th: Ty, tys: &[Ty], res: Ty, out: &mut Vec<Template>) {
        let (args, r) = self.hol.types.args(th);
        if r != res {
            return;
        }
        // each argument: a variable, or a parameter (None)
        let mut choices: Vec<Vec<Option<usize>>> = vec![Vec::new()];
        for &a in &args {
            let mut next = Vec::new();
            for c in &choices {
                for v in (0..tys.len()).filter(|&i| tys[i] == a).map(Some).chain([None]) {
                    let mut c = c.clone();
                    c.push(v);
                    next.push(c);
                }
            }
            choices = next;
            if choices.len() > 64 {
                return;
            }
        }
        // those that use many different variables first
        choices.sort_by_key(|c| {
            let mut used: Vec<usize> = c.iter().flatten().copied().collect();
            let n = used.len();
            used.sort_unstable();
            used.dedup();
            (usize::MAX - used.len(), usize::MAX - n)
        });
        let mut n = 0;
        for c in choices {
            let constant = c.iter().all(Option::is_none);
            if constant && !matches!(head, Head::Var(_)) && !(args.is_empty() && matches!(head, Head::Param)) {
                continue;
            }
            let mut m = Making { tys: tys.to_vec(), ptys: Vec::new() };
            let mut t = match head {
                Head::Const(k) => Tm::c(k),
                Head::Param => m.param(th),
                Head::Var(i) => m.var(i),
            };
            for (&a, v) in args.iter().zip(&c) {
                let x = match v {
                    Some(i) => m.var(*i),
                    None => m.param(a),
                };
                t = Tm::app(t, x);
            }
            // a parameter at the variables is that parameter
            if matches!(head, Head::Param) && eta(&t, tys.len()) {
                continue;
            }
            out.push((m.tys, m.ptys, t));
            n += 1;
            if n == MAX_HEAD {
                break;
            }
        }
    }
}

fn equal(ty: Ty, a: Tm, b: Tm) -> Tm {
    Tm::op(if ty == O { C::Iff } else { C::Eq(ty) }, [a, b])
}

/// Is `t` some head at the `n` variables in order?
fn eta(t: &Tm, n: usize) -> bool {
    let (_, args) = t.spine();
    args.len() == n && args.iter().enumerate().all(|(i, a)| *a.t() == T::B((n - 1 - i) as u32))
}
