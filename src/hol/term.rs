//! Simple types and lambda terms, with de Bruijn indices.

use rustc_hash::FxHashMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// A type, by its number in `Types`.
pub type Ty = u32;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum TyNode {
    Base(String),
    Fun(Ty, Ty),
}

#[derive(Clone, Debug)]
pub struct Types {
    nodes: Vec<TyNode>,
    map: FxHashMap<TyNode, Ty>,
}

/// The type of formulas.
pub const O: Ty = 0;
/// The type of individuals.
pub const I: Ty = 1;

impl Types {
    pub fn new() -> Self {
        let mut t = Types { nodes: Vec::new(), map: FxHashMap::default() };
        t.intern(TyNode::Base("$o".into()));
        t.intern(TyNode::Base("$i".into()));
        t
    }

    fn intern(&mut self, n: TyNode) -> Ty {
        if let Some(&t) = self.map.get(&n) {
            return t;
        }
        self.nodes.push(n.clone());
        self.map.insert(n, self.nodes.len() as Ty - 1);
        self.nodes.len() as Ty - 1
    }

    pub fn base(&mut self, name: &str) -> Ty {
        self.intern(TyNode::Base(name.into()))
    }

    pub fn fun(&mut self, a: Ty, b: Ty) -> Ty {
        self.intern(TyNode::Fun(a, b))
    }

    /// `args[0] > .. > args[n-1] > res`
    pub fn funs(&mut self, args: &[Ty], res: Ty) -> Ty {
        args.iter().rev().fold(res, |r, &a| self.fun(a, r))
    }

    pub fn split(&self, t: Ty) -> Option<(Ty, Ty)> {
        match self.nodes[t as usize] {
            TyNode::Fun(a, b) => Some((a, b)),
            TyNode::Base(_) => None,
        }
    }

    /// All the argument types of `t`, and what is left.
    pub fn args(&self, mut t: Ty) -> (Vec<Ty>, Ty) {
        let mut out = Vec::new();
        while let Some((a, b)) = self.split(t) {
            out.push(a);
            t = b;
        }
        (out, t)
    }

    pub fn show(&self, t: Ty) -> String {
        match &self.nodes[t as usize] {
            TyNode::Base(s) => s.clone(),
            TyNode::Fun(a, b) => match self.nodes[*a as usize] {
                TyNode::Base(_) => format!("{} > {}", self.show(*a), self.show(*b)),
                TyNode::Fun(..) => format!("({}) > {}", self.show(*a), self.show(*b)),
            },
        }
    }
}

/// A constant.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum C {
    /// A symbol of the problem, by number.
    User(u32),
    True,
    False,
    Not,
    And,
    Or,
    Imp,
    Iff,
    Eq(Ty),
    All(Ty),
    Ex(Ty),
    /// Choice: an element that satisfies a predicate, if some does.
    Choice(Ty),
    /// A parameter of a lambda term being lifted.
    Param(u32),
}

#[derive(PartialEq, Eq, Hash, Debug)]
pub enum T {
    /// A bound variable: the binder so many levels up.
    B(u32),
    C(C),
    A(Tm, Tm),
    L(Ty, Tm),
}

#[derive(Debug)]
struct Node {
    t: T,
    /// Bound variables below this many levels up are free in it.
    loose: u32,
    size: u32,
}

/// A lambda term.
#[derive(Clone, Debug)]
pub struct Tm(Rc<Node>);

impl PartialEq for Tm {
    fn eq(&self, other: &Tm) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || self.0.size == other.0.size && self.0.loose == other.0.loose && self.0.t == other.0.t
    }
}

impl Eq for Tm {}

impl Hash for Tm {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.0.t.hash(h);
    }
}

impl Tm {
    pub fn b(i: u32) -> Tm {
        Tm(Rc::new(Node { t: T::B(i), loose: i + 1, size: 1 }))
    }

    pub fn c(c: C) -> Tm {
        Tm(Rc::new(Node { t: T::C(c), loose: 0, size: 1 }))
    }

    pub fn app(f: Tm, x: Tm) -> Tm {
        let (loose, size) = (f.0.loose.max(x.0.loose), f.0.size.saturating_add(x.0.size));
        Tm(Rc::new(Node { t: T::A(f, x), loose, size }))
    }

    pub fn apps(f: Tm, xs: impl IntoIterator<Item = Tm>) -> Tm {
        xs.into_iter().fold(f, Tm::app)
    }

    pub fn lam(ty: Ty, b: Tm) -> Tm {
        let (loose, size) = (b.0.loose.saturating_sub(1), b.0.size.saturating_add(1));
        Tm(Rc::new(Node { t: T::L(ty, b), loose, size }))
    }

    pub fn op(c: C, xs: impl IntoIterator<Item = Tm>) -> Tm {
        Tm::apps(Tm::c(c), xs)
    }

    pub fn t(&self) -> &T {
        &self.0.t
    }

    pub fn size(&self) -> u32 {
        self.0.size
    }

    /// The head and the arguments.
    pub fn spine(&self) -> (Tm, Vec<Tm>) {
        let mut args = Vec::new();
        let mut t = self.clone();
        while let T::A(f, x) = &t.0.t {
            args.push(x.clone());
            let f = f.clone();
            t = f;
        }
        args.reverse();
        (t, args)
    }

    /// Does the variable `i` levels up occur free?
    pub fn has_var(&self, i: u32) -> bool {
        if self.0.loose <= i {
            return false;
        }
        match &self.0.t {
            T::B(j) => *j == i,
            T::C(_) => false,
            T::A(f, x) => f.has_var(i) || x.has_var(i),
            T::L(_, b) => b.has_var(i + 1),
        }
    }

    pub fn has_const(&self, c: C) -> bool {
        match &self.0.t {
            T::B(_) => false,
            T::C(d) => *d == c,
            T::A(f, x) => f.has_const(c) || x.has_const(c),
            T::L(_, b) => b.has_const(c),
        }
    }

    /// Is every free variable at least `d` levels up?
    pub fn free_of(&self, d: u32) -> bool {
        fn go(t: &Tm, lo: u32, hi: u32) -> bool {
            if t.0.loose <= lo {
                return true;
            }
            match &t.0.t {
                T::B(j) => *j < lo || *j >= hi,
                T::C(_) => true,
                T::A(f, x) => go(f, lo, hi) && go(x, lo, hi),
                T::L(_, b) => go(b, lo + 1, hi + 1),
            }
        }
        go(self, 0, d)
    }

    /// The free variables at least `cut` levels up, moved by `d` levels.
    pub fn shift(&self, d: i32, cut: u32) -> Tm {
        if d == 0 || self.0.loose <= cut {
            return self.clone();
        }
        match &self.0.t {
            T::B(i) => Tm::b((*i as i32 + d) as u32),
            T::C(_) => self.clone(),
            T::A(f, x) => Tm::app(f.shift(d, cut), x.shift(d, cut)),
            T::L(ty, b) => Tm::lam(*ty, b.shift(d, cut + 1)),
        }
    }

    /// The body of a lambda term with `a` for its variable.
    pub fn subst(&self, a: &Tm) -> Tm {
        fn go(t: &Tm, a: &Tm, d: u32) -> Tm {
            if t.0.loose <= d {
                return t.clone();
            }
            match &t.0.t {
                T::B(i) if *i == d => a.shift(d as i32, 0),
                T::B(i) => Tm::b(*i - 1),
                T::C(_) => t.clone(),
                T::A(f, x) => Tm::app(go(f, a, d), go(x, a, d)),
                T::L(ty, b) => Tm::lam(*ty, go(b, a, d + 1)),
            }
        }
        go(self, a, 0)
    }
}

/// Definitions, unfolded by `Norm`: normal forms by symbol.
pub type Defs = FxHashMap<u32, Tm>;

/// Normal forms: beta-normal, eta-short, the definitions unfolded.
pub struct Norm<'a> {
    pub defs: &'a Defs,
    /// The steps left.
    pub fuel: u64,
}

impl Norm<'_> {
    /// The normal form; `None` if it takes too many steps.
    pub fn nf(&mut self, t: &Tm) -> Option<Tm> {
        self.fuel = self.fuel.checked_sub(1)?;
        let mut h = t.clone();
        let mut args: Vec<Tm> = Vec::new();
        loop {
            let next = match h.t() {
                T::A(f, x) => {
                    args.push(x.clone());
                    f.clone()
                }
                T::L(_, b) if !args.is_empty() => {
                    self.fuel = self.fuel.checked_sub(b.size() as u64)?;
                    b.subst(&args.pop().unwrap())
                }
                T::C(C::User(c)) => match self.defs.get(c) {
                    Some(d) => d.clone(),
                    None => break,
                },
                _ => break,
            };
            h = next;
        }
        if let T::L(ty, b) = h.t() {
            let b = self.nf(b)?;
            // eta
            if let T::A(f, x) = b.t()
                && *x.t() == T::B(0)
                && !f.has_var(0)
            {
                return Some(f.shift(-1, 0));
            }
            return Some(Tm::lam(*ty, b));
        }
        let mut out = h;
        while let Some(x) = args.pop() {
            out = Tm::app(out, self.nf(&x)?);
        }
        Some(out)
    }
}
