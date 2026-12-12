//! The queues of what waits to be given: clauses in `eres`, facts in
//! `unit` (their recipes).
//!
//! A *plan* is a list of queues. Each has a number of picks, an order (one
//! to three criteria compared in turn, the number of the clause breaking
//! ties) and maybe a class of clauses, the only ones it takes. In one round
//! the first queue is asked its number of picks in a row, then the second,
//! and so on; a queue with nothing left passes its turn to the next pick.
//! With `random`, the queue of each pick is drawn instead, each with the
//! odds of its picks in a round. The orders that `eres` and `unit` always
//! had are plans (`Plan::eres`, `Plan::unit`).

use rustc_hash::FxHashSet;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};
use std::fmt;
use std::time::{Duration, Instant};

/// The most queues in a plan.
pub const MAX_QUEUES: usize = 6;
/// The most criteria in the order of a queue.
pub const MAX_CRITS: usize = 3;

/// A class of clauses, to which a queue may be restricted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// Without a positive literal.
    Neg,
    /// Without a negative literal.
    Pos,
    /// Of one literal.
    Unit,
    /// Without variables.
    Ground,
    /// With at most one positive literal.
    Horn,
    /// Descends from the goal: from the negated conjecture.
    Goal,
    /// Subsumes a hint (`--hints`) that no given clause subsumed yet.
    Hint,
    /// Depends on a part that the solver of `eres:avatar:avsoft` blamed
    /// the last time it could not keep the parts chosen before.
    Core,
    /// Of a level of the axiom selection at most this one (`lvK`).
    Level(u32),
}

impl Class {
    fn named(name: &str) -> Option<Class> {
        match name {
            "neg" => Some(Class::Neg),
            "pos" => Some(Class::Pos),
            "unit" => Some(Class::Unit),
            "ground" => Some(Class::Ground),
            "horn" => Some(Class::Horn),
            "goal" => Some(Class::Goal),
            "hint" => Some(Class::Hint),
            "core" => Some(Class::Core),
            _ => match name.strip_prefix("lv") {
                Some(k) if !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()) => {
                    k.parse().ok().map(Class::Level)
                }
                _ => None,
            },
        }
    }
}

/// The name that `Class::named` reads.
impl fmt::Display for Class {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Class::Neg => f.write_str("neg"),
            Class::Pos => f.write_str("pos"),
            Class::Unit => f.write_str("unit"),
            Class::Ground => f.write_str("ground"),
            Class::Horn => f.write_str("horn"),
            Class::Goal => f.write_str("goal"),
            Class::Hint => f.write_str("hint"),
            Class::Core => f.write_str("core"),
            Class::Level(k) => write!(f, "lv{k}"),
        }
    }
}

/// A criterion of the order of a queue: the smallest value comes first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Crit {
    /// The number of the clause: the oldest first.
    Age,
    /// The weight, with the parameters of the strategy
    /// (`crate::weights`).
    W,
    /// The weight in symbols, whatever the parameters.
    Sym,
    /// Inference steps from the input on the longest path of the
    /// derivation.
    Depth,
    /// The number of literals.
    Lits,
    /// The number of positive literals.
    PLits,
    /// The number of distinct variables.
    Vars,
    /// The weight of the heaviest literal.
    MaxLit,
    /// The occurrences of symbols that no goal clause has.
    Far,
    /// The level of the axiom selection: the least of its inputs.
    Level,
    /// A number drawn from the seed of the plan and the number of the
    /// clause: a random order, the same in every run with that seed.
    Rnd,
    /// 0 for the clauses of the class, 1 for the others: the class first.
    Is(Class),
}

impl Crit {
    fn named(name: &str) -> Option<Crit> {
        match name {
            "age" => Some(Crit::Age),
            "w" => Some(Crit::W),
            "sym" => Some(Crit::Sym),
            "depth" => Some(Crit::Depth),
            "lits" => Some(Crit::Lits),
            "plits" => Some(Crit::PLits),
            "vars" => Some(Crit::Vars),
            "maxlit" => Some(Crit::MaxLit),
            "far" => Some(Crit::Far),
            "level" => Some(Crit::Level),
            "rnd" => Some(Crit::Rnd),
            _ => Class::named(name).map(Crit::Is),
        }
    }
}

/// The name that `Crit::named` reads.
impl fmt::Display for Crit {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let name = match self {
            Crit::Age => "age",
            Crit::W => "w",
            Crit::Sym => "sym",
            Crit::Depth => "depth",
            Crit::Lits => "lits",
            Crit::PLits => "plits",
            Crit::Vars => "vars",
            Crit::MaxLit => "maxlit",
            Crit::Far => "far",
            Crit::Level => "level",
            Crit::Rnd => "rnd",
            Crit::Is(class) => return class.fmt(f),
        };
        f.write_str(name)
    }
}

/// One queue of a plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QueueSpec {
    /// Picks in a round; 0: the queue is not used.
    pub picks: u32,
    /// The criteria compared in turn, each with "largest first".
    pub order: [(Crit, bool); MAX_CRITS],
    pub crits: u8,
    /// Only the clauses of the class enter it, or with `true` only the
    /// others.
    pub only: Option<(Class, bool)>,
}

impl QueueSpec {
    fn new(picks: u32, order: &[(Crit, bool)], only: Option<(Class, bool)>) -> Self {
        let mut o = [(Crit::Age, false); MAX_CRITS];
        o[..order.len()].copy_from_slice(order);
        QueueSpec { picks, order: o, crits: order.len() as u8, only }
    }

    fn order(&self) -> &[(Crit, bool)] {
        &self.order[..self.crits as usize]
    }

    fn takes(&self, f: &Features) -> bool {
        self.only.is_none_or(|(class, others)| f.is(class) != others)
    }
}

/// A list of queues. Of fixed size, so that the options of a search stay
/// `Copy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    pub queues: [QueueSpec; MAX_QUEUES],
    pub len: u8,
    /// The seed of the criterion `rnd` and of the draws of `random`.
    pub seed: u32,
    /// The queue of each pick is drawn, each with the odds of its picks in
    /// a round, instead of the queues taking turns.
    pub random: bool,
}

impl Plan {
    fn new(queues: &[QueueSpec]) -> Plan {
        let mut q = [QueueSpec::new(0, &[(Crit::Age, false)], None); MAX_QUEUES];
        q[..queues.len()].copy_from_slice(queues);
        Plan { queues: q, len: queues.len() as u8, seed: 0, random: false }
    }

    pub fn queues(&self) -> &[QueueSpec] {
        &self.queues[..self.len as usize]
    }

    /// Reads a plan written as `1age/4w@neg/4w@-neg`: queues separated by
    /// `/`, each its number of picks, its criteria separated by `.` (`-`
    /// before one: largest first), then maybe `@` and a class (`@-`: the
    /// clauses not in it). `None` if it is not one, or if no queue is used.
    pub fn parse(s: &str) -> Option<Plan> {
        let mut queues = Vec::new();
        for q in s.split('/') {
            let (body, only) = match q.split_once('@') {
                Some((body, class)) => match class.strip_prefix('-') {
                    Some(class) => (body, Some((Class::named(class)?, true))),
                    None => (body, Some((Class::named(class)?, false))),
                },
                None => (q, None),
            };
            let digits = body.find(|c: char| !c.is_ascii_digit()).unwrap_or(body.len());
            let picks = body[..digits].parse().ok()?;
            let mut order = Vec::new();
            for c in body[digits..].split('.') {
                order.push(match c.strip_prefix('-') {
                    Some(c) => (Crit::named(c)?, true),
                    None => (Crit::named(c)?, false),
                });
            }
            if order.len() > MAX_CRITS {
                return None;
            }
            queues.push(QueueSpec::new(picks, &order, only));
        }
        if queues.len() > MAX_QUEUES || queues.iter().all(|q| q.picks == 0) {
            return None;
        }
        Some(Plan::new(&queues))
    }

    /// The order of `eres:aN`: of every nine picks, `age` by age (with
    /// `depth`: by depth, then weight), the others by weight, half of them
    /// (rounded up) among the clauses without a positive literal and half
    /// among the others.
    pub fn eres(age: u64, depth: bool) -> Plan {
        let age = age.min(9) as u32;
        let first: &[(Crit, bool)] =
            if depth { &[(Crit::Depth, false), (Crit::W, false)] } else { &[(Crit::Age, false)] };
        let neg = (9 - age).div_ceil(2);
        Plan::new(&[
            QueueSpec::new(age, first, None),
            QueueSpec::new(neg, &[(Crit::W, false)], Some((Class::Neg, false))),
            QueueSpec::new(9 - age - neg, &[(Crit::W, false)], Some((Class::Neg, true))),
        ])
    }

    /// The order of `unit:rN`: `ratio` lightest facts per oldest one.
    pub fn unit(ratio: usize) -> Plan {
        let ratio = ratio.min(u32::MAX as usize) as u32;
        Plan::new(&[
            QueueSpec::new(ratio, &[(Crit::W, false)], None),
            QueueSpec::new(1, &[(Crit::Age, false)], None),
        ])
    }

    /// Does a queue order by `c`?
    pub fn uses(&self, c: Crit) -> bool {
        self.queues().iter().any(|q| q.order().iter().any(|&(x, _)| x == c))
    }

    /// Does a queue order by class `c`, or take only the clauses in it or
    /// only those out of it?
    pub fn uses_class(&self, c: Class) -> bool {
        self.uses(Crit::Is(c)) || self.queues().iter().any(|q| q.only.is_some_and(|(x, _)| x == c))
    }

    /// Does a queue order by level, by a class `lvK`, or take only the
    /// clauses in one or only those out of it?
    pub fn uses_level(&self) -> bool {
        let lv = |c: Class| matches!(c, Class::Level(_));
        self.queues().iter().any(|q| {
            q.order().iter().any(|&(x, _)| x == Crit::Level || matches!(x, Crit::Is(c) if lv(c)))
                || q.only.is_some_and(|(c, _)| lv(c))
        })
    }

    /// The queue of pick `part` of a round, and its picks from there to the
    /// end of its turn.
    fn queue_of(&self, mut part: u64) -> (usize, u64) {
        for (i, q) in self.queues().iter().enumerate() {
            if part < q.picks as u64 {
                return (i, q.picks as u64 - part);
            }
            part -= q.picks as u64;
        }
        unreachable!("a pick of a round is in one of its queues")
    }
}

/// A plan as `Plan::parse` reads it.
impl fmt::Display for Plan {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for (k, q) in self.queues().iter().enumerate() {
            let sep = if k > 0 { "/" } else { "" };
            let order: Vec<String> = q
                .order()
                .iter()
                .map(|&(c, largest)| format!("{}{c}", if largest { "-" } else { "" }))
                .collect();
            write!(f, "{sep}{}{}", q.picks, order.join("."))?;
            if let Some((class, others)) = q.only {
                write!(f, "@{}{class}", if others { "-" } else { "" })?;
            }
        }
        Ok(())
    }
}

/// What the queues know of a clause. `maxlit` and `far` may be left 0
/// when the plan does not use them (`Plan::uses`).
#[derive(Clone, Copy, Debug, Default)]
pub struct Features {
    /// Its number: clauses are numbered in the order they are made, and
    /// pushed in that order.
    pub id: u32,
    pub w: u32,
    pub sym: u32,
    pub depth: u32,
    /// Its literals, and the positive ones among them.
    pub lits: u32,
    pub plits: u32,
    /// Its distinct variables: none if it is ground.
    pub vars: u32,
    /// The weight of its heaviest literal.
    pub maxlit: u32,
    /// Its occurrences of symbols foreign to the goal.
    pub far: u32,
    /// It descends from the goal.
    pub goal: bool,
    /// It subsumes a hint.
    pub hint: bool,
    /// It depends on a part of the last core (`Class::Core`).
    pub core: bool,
    /// The least level of the inputs it comes from, as the axiom selection
    /// reaches them (`Using::input_levels`).
    pub level: u32,
}

/// Mixes the bits of `x` (the output function of splitmix64).
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// The next number of the generator of state `s` (splitmix64).
fn draw(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    mix(*s)
}

impl Features {
    /// The value of criterion `c`; `seed` is that of the plan.
    fn value(&self, c: Crit, seed: u32) -> u32 {
        match c {
            Crit::Age => self.id,
            Crit::W => self.w,
            Crit::Sym => self.sym,
            Crit::Depth => self.depth,
            Crit::Lits => self.lits,
            Crit::PLits => self.plits,
            Crit::Vars => self.vars,
            Crit::MaxLit => self.maxlit,
            Crit::Far => self.far,
            Crit::Level => self.level,
            Crit::Rnd => (draw(&mut ((seed as u64) << 32 | self.id as u64)) >> 32) as u32,
            Crit::Is(class) => !self.is(class) as u32,
        }
    }

    fn is(&self, c: Class) -> bool {
        match c {
            Class::Neg => self.plits == 0,
            Class::Pos => self.plits == self.lits,
            Class::Unit => self.lits == 1,
            Class::Ground => self.vars == 0,
            Class::Horn => self.plits <= 1,
            Class::Goal => self.goal,
            Class::Hint => self.hint,
            Class::Core => self.core,
            Class::Level(k) => self.level <= k,
        }
    }
}

type Key = [u32; MAX_CRITS];

/// The key of a clause in queue `q`: the values of its criteria in turn,
/// turned over where the order says largest first, then zeros.
fn key(q: &QueueSpec, f: &Features, seed: u32) -> Key {
    let mut key = [0; MAX_CRITS];
    for (k, &(c, largest)) in key.iter_mut().zip(q.order()) {
        let v = f.value(c, seed);
        *k = if largest { u32::MAX - v } else { v };
    }
    key
}

/// The key of a list or heap of one criterion: that value, then zeros.
fn key_of(v: u32) -> Key {
    let mut key = [0; MAX_CRITS];
    key[0] = v;
    key
}

/// A queue ordered by age is a list, since clauses come in the order of
/// their numbers; one with one criterion is a heap of (value, number)
/// pairs; one with more, a heap of keys. So the usual plans use no more
/// memory than separate containers did (`unit` keeps millions of recipes).
enum Heap {
    Fifo(VecDeque<u32>),
    One(BinaryHeap<Reverse<(u32, u32)>>),
    Many(BinaryHeap<Reverse<(Key, u32)>>),
}

impl Heap {
    fn new(q: &QueueSpec) -> Heap {
        match q.order() {
            [(Crit::Age, false), ..] => Heap::Fifo(VecDeque::new()),
            [_] => Heap::One(BinaryHeap::new()),
            _ => Heap::Many(BinaryHeap::new()),
        }
    }

    fn push(&mut self, q: &QueueSpec, f: &Features, seed: u32) {
        match self {
            Heap::Fifo(l) => l.push_back(f.id),
            Heap::One(h) => h.push(Reverse((key(q, f, seed)[0], f.id))),
            Heap::Many(h) => h.push(Reverse((key(q, f, seed), f.id))),
        }
    }

    fn len(&self) -> usize {
        match self {
            Heap::Fifo(l) => l.len(),
            Heap::One(h) => h.len(),
            Heap::Many(h) => h.len(),
        }
    }

    fn retain(&mut self, mut keep: impl FnMut(u32) -> bool) {
        match self {
            Heap::Fifo(l) => l.retain(|&c| keep(c)),
            Heap::One(h) => h.retain(|e| keep(e.0.1)),
            Heap::Many(h) => h.retain(|e| keep(e.0.1)),
        }
    }

    /// Its first `m` entries for which `live` holds, in order, with their
    /// keys (in a list, the number of the clause). One pass over a heap,
    /// and a sort of `m` entries.
    fn first(&self, m: usize, live: impl Fn(u32) -> bool) -> Vec<(Key, u32)> {
        let mut v: Vec<(Key, u32)> = match self {
            Heap::Fifo(l) => {
                return l.iter().filter(|&&c| live(c)).take(m).map(|&c| (key_of(c), c)).collect();
            }
            Heap::One(h) => h.iter().filter(|e| live(e.0.1)).map(|&Reverse((x, c))| (key_of(x), c)).collect(),
            Heap::Many(h) => h.iter().filter(|e| live(e.0.1)).map(|e| e.0).collect(),
        };
        if v.len() > m {
            v.select_nth_unstable(m);
            v.truncate(m);
        }
        v.sort_unstable();
        v
    }

    fn pop(&mut self) -> Option<u32> {
        match self {
            Heap::Fifo(l) => l.pop_front(),
            Heap::One(h) => h.pop().map(|Reverse((_, id))| id),
            Heap::Many(h) => h.pop().map(|Reverse((_, id))| id),
        }
    }
}

/// Whose turn it is.
#[derive(Clone, Copy)]
struct Turns {
    /// Picks made so far.
    picks: u64,
    /// With `random`, the state of the generator that draws the queues.
    draws: u64,
}

impl Turns {
    /// One pick of `plan`, of `total` picks a round: `next(q)` takes the
    /// next clause of queue `q`, if it has one. From the queue whose turn
    /// it is (or that is drawn) or, when it has none left, from the queue
    /// of the next pick, and so on for one round.
    fn pick(&mut self, plan: &Plan, total: u64, mut next: impl FnMut(usize) -> Option<u32>) -> Option<u32> {
        if plan.random {
            self.picks = draw(&mut self.draws) % total;
        }
        let mut left = total;
        while left > 0 {
            let (q, rest) = plan.queue_of(self.picks % total);
            self.picks += 1;
            left -= 1;
            if let Some(c) = next(q) {
                return Some(c);
            }
            // its other picks of this round pass their turn too
            let skip = (rest - 1).min(left);
            self.picks += skip;
            left -= skip;
        }
        None
    }
}

/// The queues of a plan, filled.
pub struct Queues {
    plan: Plan,
    heaps: Vec<Heap>,
    /// Picks of one round: the sum of those of the queues.
    total: u64,
    turns: Turns,
    /// With `lrs`, the limits of the queues, if some queue has one: a new
    /// clause beyond the limit of every queue that takes it will not be
    /// given in time.
    limits: Option<Vec<Option<Key>>>,
    /// The clauses pushed and neither picked nor dropped by `retain`
    /// (those that the caller lets die otherwise count until then), and
    /// those left by the last `retain`.
    held: usize,
    retained: usize,
}

impl Queues {
    pub fn new(plan: Plan) -> Self {
        let heaps = plan.queues().iter().map(Heap::new).collect();
        let total = plan.queues().iter().map(|q| q.picks as u64).sum();
        let turns = Turns { picks: 0, draws: mix(plan.seed as u64) };
        Queues { plan, heaps, total, turns, limits: None, held: 0, retained: 0 }
    }

    /// Does a queue order by `c`?
    pub fn uses(&self, c: Crit) -> bool {
        self.plan.uses(c)
    }

    /// Put a clause into every used queue that takes it; false if none
    /// does (then it is never given).
    pub fn push(&mut self, f: &Features) -> bool {
        let mut taken = false;
        for (q, h) in self.plan.queues().iter().zip(&mut self.heaps) {
            if q.picks > 0 && q.takes(f) {
                h.push(q, f, self.plan.seed);
                taken = true;
            }
        }
        self.held += taken as usize;
        taken
    }

    /// The next clause for which `live` holds (entries for which it fails
    /// are dropped), as `Turns::pick` says.
    pub fn pick(&mut self, mut live: impl FnMut(u32) -> bool) -> Option<u32> {
        let heaps = &mut self.heaps;
        let c = self.turns.pick(&self.plan, self.total, |q| {
            while let Some(c) = heaps[q].pop() {
                if live(c) {
                    return Some(c);
                }
            }
            None
        });
        self.held = self.held.saturating_sub(c.is_some() as usize);
        c
    }

    /// The last pick does not count.
    pub fn unpick(&mut self) {
        self.turns.picks -= 1;
    }

    /// The entries of the queues: at least the clauses that wait.
    pub fn entries(&self) -> usize {
        self.heaps.iter().map(Heap::len).sum()
    }

    /// The clauses that wait, as far as the queues know (`held`), and how
    /// many more than the last `retain` left.
    pub fn held(&self) -> (usize, usize) {
        (self.held, self.held.saturating_sub(self.retained))
    }

    /// Keep the entries for which `keep` holds; it is asked once per
    /// entry, so once per queue that holds the clause.
    pub fn retain(&mut self, mut keep: impl FnMut(u32) -> bool) {
        let mut left = FxHashSet::default();
        for h in &mut self.heaps {
            h.retain(|c| {
                let k = keep(c);
                if k {
                    left.insert(c);
                }
                k
            });
        }
        (self.held, self.retained) = (left.len(), left.len());
    }

    /// Replays the next `n` picks among the clauses for which `live`
    /// holds, taking nothing: what they would take if no clause came in.
    /// The limit of each queue (the key of its first clause not taken,
    /// none if the replay emptied it), and the clauses taken. A queue's
    /// replay never passes more than `n` entries, all taken, so its first
    /// `n + 1` entries are enough.
    pub fn reach(&self, n: usize, live: impl Fn(u32) -> bool) -> (Vec<Option<Key>>, FxHashSet<u32>) {
        let lists: Vec<Vec<(Key, u32)>> = self.heaps.iter().map(|h| h.first(n + 1, &live)).collect();
        let mut at = vec![0; lists.len()];
        let mut reached = FxHashSet::default();
        let mut turns = self.turns;
        for _ in 0..n {
            let next = |q: usize| {
                while let Some(&(_, c)) = lists[q].get(at[q]) {
                    at[q] += 1;
                    if reached.insert(c) {
                        return Some(c);
                    }
                }
                None
            };
            if turns.pick(&self.plan, self.total, next).is_none() {
                break;
            }
        }
        let limits = lists
            .iter()
            .zip(at)
            .map(|(l, i)| l[i..].iter().find(|e| !reached.contains(&e.1)).map(|e| e.0))
            .collect();
        (limits, reached)
    }

    /// With `lrs`: set the limits of the queues to what the next `n` picks
    /// reach (`reach`); none if they reach every clause.
    pub fn limit(&mut self, n: usize, live: impl Fn(u32) -> bool) {
        self.limits = None;
        if n < self.entries() {
            let (limits, _) = self.reach(n, live);
            self.limits = limits.iter().any(Option::is_some).then_some(limits);
        }
    }

    pub fn limited(&self) -> bool {
        self.limits.is_some()
    }

    /// Is a new clause beyond the limit of every queue that would take it?
    /// Strictly beyond: a clause with the key of a limit is kept. In a
    /// queue by age, a new clause is beyond any limit.
    pub fn beyond(&self, f: &Features) -> bool {
        let Some(limits) = &self.limits else { return false };
        let seed = self.plan.seed;
        let mut queues = self.plan.queues().iter().zip(limits);
        queues.all(|(q, l)| q.picks == 0 || !q.takes(f) || l.is_some_and(|l| key(q, f, seed) > l))
    }
}

/// When a limited resource strategy (`lrs`) sets the limits of the queues,
/// and for how many more picks, as Vampire's: from the rate of the picks
/// so far and the time left, or from a bound on the given clauses.
pub struct Lrs {
    /// The estimate is multiplied by `coef` tenths.
    coef: u32,
    /// The bound on the given clauses (`actN`), if not 0: the plan is for
    /// it alone and never reads the clock, so that a run can be repeated.
    act: u32,
    /// The end of the search, if it has a time limit.
    pub end: Option<Instant>,
    /// The first pick from the queues, and the picks since.
    start: Option<Instant>,
    picks: u64,
    /// The clauses given (with `act`) or generated at the last update.
    last: usize,
    /// The time spent on updates.
    spent: Duration,
}

impl Lrs {
    pub fn new(coef: u32, act: u32) -> Lrs {
        Lrs { coef, act, end: None, start: None, picks: 0, last: 0, spent: Duration::ZERO }
    }

    /// Called at every pick from the queues, with the clauses given and
    /// generated so far: if the limits are due for an update, the picks
    /// that the search can still make, times `coef` tenths. With `act`:
    /// every twentieth of it, the given clauses left. With a time limit:
    /// not before 10 picks nor before 5 % of the time, then every 500
    /// clauses generated (50 once there are limits), and not while
    /// updates took more than 5 % of the time; the picks so far times the
    /// time left over the time spent. Else never.
    pub fn plan(&mut self, given: usize, generated: usize, limited: bool) -> Option<usize> {
        self.picks += 1;
        if self.act != 0 {
            let act = self.act as usize;
            if given < self.last + (act / 20).max(1) {
                return None;
            }
            self.last = given;
            return Some(act.saturating_sub(given) * self.coef as usize / 10);
        }
        let end = self.end?;
        let start = *self.start.get_or_insert_with(Instant::now);
        if self.picks <= 10 || generated < self.last + if limited { 50 } else { 500 } {
            return None;
        }
        let now = Instant::now();
        let (elapsed, left) = (now - start, end.saturating_duration_since(now));
        if elapsed < end.saturating_duration_since(start) / 20 || self.spent > elapsed / 20 {
            return None;
        }
        self.last = generated;
        let n = self.picks as u128 * left.as_nanos() * self.coef as u128 / (elapsed.as_nanos().max(1) * 10);
        Some(n.min(usize::MAX as u128) as usize)
    }

    /// Count the time of an update.
    pub fn charge(&mut self, time: Duration) {
        self.spent += time;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn clause(id: u32, w: u32, depth: u32, neg: bool) -> Features {
        Features { id, w, depth, lits: 1, plits: !neg as u32, ..Features::default() }
    }

    fn picks(q: &mut Queues, n: usize) -> Vec<u32> {
        (0..n).map_while(|_| q.pick(|_| true)).collect()
    }

    #[test]
    fn plans_are_read() {
        for age in 0..=9 {
            let neg = (9 - age as u32).div_ceil(2);
            let text = format!("{age}age/{neg}w@neg/{}w@-neg", 9 - age as u32 - neg);
            assert_eq!(Plan::parse(&text), Some(Plan::eres(age, false)));
            let text = format!("{age}depth.w/{neg}w@neg/{}w@-neg", 9 - age as u32 - neg);
            assert_eq!(Plan::parse(&text), Some(Plan::eres(age, true)));
        }
        let p = Plan::parse("2-depth.w.age@-neg").unwrap();
        assert_eq!(p.queues()[0].order(), [(Crit::Depth, true), (Crit::W, false), (Crit::Age, false)]);
        assert_eq!(p.queues()[0].only, Some((Class::Neg, true)));
        for bad in [
            "",
            "w",
            "1",
            "1age.",
            "1age/",
            "1size",
            "1w@size",
            "1w@-",
            "1unit@w",
            "1w@",
            "0w/0age",
            "1age.w.depth.age",
            "1w/1w/1w/1w/1w/1w/1w",
            "99999999999w",
        ] {
            assert_eq!(Plan::parse(bad), None, "{bad}");
        }
        assert!(Plan::parse("1w/1w/1w/1w/1w/1w").is_some());
        assert_eq!(Plan::parse("4w/1age"), Some(Plan::unit(4)));
        assert_eq!(Plan::parse("0w/1age"), Some(Plan::unit(0)));
        assert!(Plan::parse("2depth.w/3w").unwrap().uses(Crit::Depth));
        assert_eq!(
            Plan::parse("1age/3goal.rnd").unwrap().queues()[1].order(),
            [(Crit::Is(Class::Goal), false), (Crit::Rnd, false)]
        );
        assert!(!Plan::unit(4).uses(Crit::Depth));
    }

    #[test]
    fn eres_plans_take_nine_picks() {
        for age in 0..=9 {
            let p = Plan::eres(age, false);
            assert_eq!(p.queues().iter().map(|q| q.picks).sum::<u32>(), 9);
            assert_eq!(p.queues()[0].picks as u64, age);
        }
        assert_eq!(Plan::eres(2, false).queues()[1].picks, 4);
        assert_eq!(Plan::eres(2, false).queues()[2].picks, 3);
    }

    #[test]
    fn queues_take_turns() {
        // one oldest, two lightest negative, two lightest others
        let spec = [
            QueueSpec::new(1, &[(Crit::Age, false)], None),
            QueueSpec::new(2, &[(Crit::W, false)], Some((Class::Neg, false))),
            QueueSpec::new(2, &[(Crit::W, false)], Some((Class::Neg, true))),
        ];
        let mut q = Queues::new(Plan::new(&spec));
        let ws = [9, 8, 7, 6, 5, 4, 3, 2, 1, 0];
        for (id, &w) in ws.iter().enumerate() {
            q.push(&clause(id as u32, w, 0, id % 2 == 0));
        }
        let mut seen = std::collections::HashSet::new();
        let order: Vec<u32> = (0..10).filter_map(|_| q.pick(|c| seen.insert(c))).collect();
        assert_eq!(order, [0, 8, 6, 9, 7, 1, 4, 2, 5, 3]);
    }

    #[test]
    fn an_empty_queue_passes_its_turn() {
        let spec = [
            QueueSpec::new(2, &[(Crit::W, false)], Some((Class::Neg, false))),
            QueueSpec::new(1, &[(Crit::Age, false)], Some((Class::Neg, true))),
        ];
        let mut q = Queues::new(Plan::new(&spec));
        for id in 0..3 {
            q.push(&clause(id, 10 - id, 0, false));
        }
        assert_eq!(picks(&mut q, 5), [0, 1, 2]);
        // the round goes on where it was
        q.push(&clause(3, 1, 0, true));
        q.push(&clause(4, 0, 0, false));
        assert_eq!(picks(&mut q, 5), [3, 4]);
    }

    #[test]
    fn several_criteria_and_largest_first() {
        let spec = [QueueSpec::new(1, &[(Crit::Depth, false), (Crit::W, true)], None)];
        let mut q = Queues::new(Plan::new(&spec));
        q.push(&clause(0, 5, 2, false));
        q.push(&clause(1, 3, 1, false));
        q.push(&clause(2, 7, 1, false));
        q.push(&clause(3, 7, 1, false));
        assert_eq!(picks(&mut q, 4), [2, 3, 1, 0]);
    }

    #[test]
    fn classes_and_shapes() {
        let p =
            Plan::parse("1age/2unit.w/2horn.lits.w/1-depth.sym/1-ground.vars@-pos/1goal.far.w@-neg").unwrap();
        assert_eq!(p.queues()[1].order(), [(Crit::Is(Class::Unit), false), (Crit::W, false)]);
        assert_eq!(p.queues()[4].order(), [(Crit::Is(Class::Ground), true), (Crit::Vars, false)]);
        assert_eq!(p.queues()[4].only, Some((Class::Pos, true)));
        assert_eq!(
            p.queues()[5].order(),
            [(Crit::Is(Class::Goal), false), (Crit::Far, false), (Crit::W, false)]
        );
        assert!(p.uses(Crit::Lits) && p.uses(Crit::Sym) && !p.uses(Crit::MaxLit));
        assert!(p.uses_class(Class::Pos) && p.uses_class(Class::Goal) && p.uses_class(Class::Neg));
        assert!(!Plan::parse("1w/1unit.age").unwrap().uses_class(Class::Horn));
        let f = |lits, plits, vars| Features { lits, plits, vars, ..Features::default() };
        let is =
            |x: Features| [Class::Neg, Class::Pos, Class::Unit, Class::Ground, Class::Horn].map(|c| x.is(c));
        assert_eq!(is(f(1, 0, 0)), [true, false, true, true, true]);
        assert_eq!(is(f(1, 1, 2)), [false, true, true, false, true]);
        assert_eq!(is(f(3, 2, 1)), [false, false, false, false, false]);
        assert_eq!(is(f(2, 2, 0)), [false, true, false, true, false]);
        assert!(Features { goal: true, ..f(1, 1, 1) }.is(Class::Goal) && !f(1, 1, 1).is(Class::Goal));
        assert!(Features { hint: true, ..f(1, 1, 1) }.is(Class::Hint) && !f(1, 1, 1).is(Class::Hint));
        assert!(Plan::parse("1age/4hint.w").unwrap().uses_class(Class::Hint));
        assert!(Features { core: true, ..f(1, 1, 1) }.is(Class::Core) && !f(1, 1, 1).is(Class::Core));
        assert!(Plan::parse("1age/4core.w@neg/4w@-neg").unwrap().uses_class(Class::Core));
        let l = Plan::parse("1level.w/2w@lv0/2lv12.w@-lv1").unwrap();
        assert_eq!(l.queues()[0].order(), [(Crit::Level, false), (Crit::W, false)]);
        assert_eq!(l.queues()[1].only, Some((Class::Level(0), false)));
        assert_eq!(l.queues()[2].order(), [(Crit::Is(Class::Level(12)), false), (Crit::W, false)]);
        assert_eq!(l.queues()[2].only, Some((Class::Level(1), true)));
        for bad in ["1lv", "1w@lv", "1w@lvx", "1w@lv+1", "1lvage"] {
            assert_eq!(Plan::parse(bad), None, "{bad}");
        }
        let at = |level| Features { level, ..f(1, 1, 1) };
        assert!(at(0).is(Class::Level(0)) && at(2).is(Class::Level(2)) && !at(3).is(Class::Level(2)));
        assert!(Plan::parse("1age/4w@-hint").unwrap().uses_class(Class::Hint));
        assert!(!p.uses_class(Class::Hint) && p.uses_class(Class::Pos) && p.uses_class(Class::Goal));
        assert!(!p.uses_level() && Plan::parse("1age/4w@lv2").unwrap().uses_level());
        assert!(Plan::parse("1level.w").unwrap().uses_level());
        assert!(Plan::parse("1age/1lv3.w").unwrap().uses_level());
        // units first, the lightest of them; then the others by weight
        let spec = [QueueSpec::new(1, &[(Crit::Is(Class::Unit), false), (Crit::W, false)], None)];
        let mut q = Queues::new(Plan::new(&spec));
        let clauses = [(2, 5), (1, 9), (3, 1), (1, 4)];
        for (id, &(lits, w)) in clauses.iter().enumerate() {
            q.push(&Features { id: id as u32, w, lits, ..Features::default() });
        }
        assert_eq!(picks(&mut q, 4), [3, 1, 2, 0]);
        // the most literals first, ties by the heaviest literal
        let spec = [QueueSpec::new(1, &[(Crit::Lits, true), (Crit::MaxLit, false)], None)];
        let mut q = Queues::new(Plan::new(&spec));
        let clauses = [(2, 5), (1, 9), (2, 3), (3, 4)];
        for (id, &(lits, maxlit)) in clauses.iter().enumerate() {
            q.push(&Features { id: id as u32, maxlit, lits, ..Features::default() });
        }
        assert_eq!(picks(&mut q, 4), [3, 2, 0, 1]);
    }

    #[test]
    fn the_seed_gives_the_random_order() {
        let order = |plan: &str, seed, random| {
            let plan = Plan { seed, random, ..Plan::parse(plan).unwrap() };
            let mut q = Queues::new(plan);
            for id in 0..40 {
                q.push(&clause(id, id % 7, 0, id % 3 == 0));
            }
            let mut seen = std::collections::HashSet::new();
            (0..40).filter_map(|_| q.pick(|c| seen.insert(c))).collect::<Vec<u32>>()
        };
        for (plan, random) in [("1rnd", false), ("1age/2w@neg/2w@-neg", true), ("1rnd/1age", true)] {
            assert_eq!(order(plan, 7, random), order(plan, 7, random));
            assert_ne!(order(plan, 7, random), order(plan, 8, random));
            assert_eq!(order(plan, 7, random).len(), 40);
        }
        // the queues are drawn with the odds of their picks: of 4000 picks
        // from two queues that never run out, about 4 in 5 from the first
        let mut q = Queues::new(Plan { random: true, ..Plan::parse("4w@neg/1w@-neg").unwrap() });
        for id in 0..8000 {
            q.push(&clause(id, 0, 0, id % 2 == 0));
        }
        let neg = (0..4000).filter(|_| q.pick(|_| true).unwrap().is_multiple_of(2)).count();
        assert!((3000..3400).contains(&neg), "{neg}");
    }

    #[test]
    fn the_replay_takes_what_the_picks_take() {
        for (plan, random) in [("1age/2w@neg/2w@-neg", false), ("3w/1age", true), ("1depth.-w/2rnd", false)] {
            let mut q = Queues::new(Plan { seed: 3, random, ..Plan::parse(plan).unwrap() });
            for id in 0..40 {
                q.push(&clause(id, id * 7 % 11, id % 4, id % 3 == 0));
            }
            let mut taken = std::collections::HashSet::new();
            for _ in 0..5 {
                q.pick(|c| taken.insert(c));
            }
            let (limits, reached) = q.reach(12, |c| !taken.contains(&c));
            assert_eq!(limits.len(), q.plan.queues().len());
            let next: FxHashSet<u32> = (0..12).filter_map(|_| q.pick(|c| taken.insert(c))).collect();
            assert_eq!(reached, next, "{plan}");
        }
    }

    #[test]
    fn limits_are_the_first_clauses_not_reached() {
        // by age once, by weight twice
        let mut q = Queues::new(Plan::parse("1age/2w").unwrap());
        for (id, w) in [5, 1, 4, 2, 6, 3].into_iter().enumerate() {
            q.push(&clause(id as u32, w, 0, false));
        }
        let (limits, reached) = q.reach(3, |_| true);
        assert_eq!(reached, FxHashSet::from_iter([0, 1, 3]));
        assert_eq!(limits, [Some(key_of(2)), Some(key_of(3))]);
        let (limits, reached) = q.reach(5, |_| true);
        assert_eq!(reached, FxHashSet::from_iter([0, 1, 3, 2, 5]));
        assert_eq!(limits, [Some(key_of(4)), Some(key_of(6))]);
        // a queue that the replay empties has no limit
        assert_eq!(q.reach(6, |_| true).0, [None, None]);
        // a new clause beyond every limit goes; one as heavy as the limit
        // of the weight queue stays (a new one is beyond any limit by age)
        q.limit(3, |_| true);
        assert!(q.limited());
        assert!(!q.beyond(&clause(6, 3, 0, false)) && q.beyond(&clause(6, 4, 0, false)));
        q.limit(6, |_| true);
        assert!(!q.limited() && !q.beyond(&clause(6, 9, 0, false)));
        q.limit(100, |_| true);
        assert!(!q.limited());
    }

    #[test]
    fn a_queue_that_does_not_take_a_clause_does_not_keep_it() {
        let mut q = Queues::new(Plan::parse("1w@neg/1w@-neg").unwrap());
        for id in 0..10 {
            q.push(&clause(id, id, 0, id < 5));
        }
        q.limit(4, |_| true);
        // limits 2 and 7: a clause is judged by the queue that takes it
        assert!(!q.beyond(&clause(10, 3, 0, false)));
        assert!(q.beyond(&clause(10, 3, 0, true)));
        // the negative queue runs out: the positive one takes its turns
        let (limits, reached) = q.reach(6, |c| !(2..=4).contains(&c));
        assert_eq!(reached, FxHashSet::from_iter([0, 5, 1, 6, 7, 8]));
        assert_eq!(limits, [None, Some(key_of(9))]);
    }

    #[test]
    fn lrs_plans_for_the_bound_or_the_time() {
        // with act60: every 3 given clauses, those left (times lrs5)
        let mut lrs = Lrs::new(5, 60);
        assert_eq!(lrs.plan(2, 0, false), None);
        assert_eq!(lrs.plan(3, 0, false), Some(28));
        assert_eq!(lrs.plan(5, 900, true), None);
        assert_eq!(lrs.plan(6, 900, true), Some(27));
        // without act or time limit, never
        let mut lrs = Lrs::new(10, 0);
        assert!((0..1000).all(|i| lrs.plan(i, i * 1000, i > 500).is_none()));
        // not before 5 % of the time
        lrs.end = Some(Instant::now() + Duration::from_secs(3600));
        assert!((0..1000).all(|i| lrs.plan(i, i * 1000, false).is_none()));
    }

    #[test]
    fn the_queues_count_what_they_hold() {
        let mut q = Queues::new(Plan::eres(1, false));
        for id in 0..10 {
            q.push(&clause(id, id, 0, id % 2 == 0));
        }
        assert_eq!((q.held(), q.entries()), ((10, 10), 20));
        assert_eq!(q.pick(|_| true), Some(0));
        assert_eq!((q.held(), q.entries()), ((9, 9), 19));
        // clause 0 is still in a queue by weight: the caller drops it
        let mut asked = Vec::new();
        q.retain(|c| {
            asked.push(c);
            c >= 5
        });
        assert_eq!((q.held(), q.entries()), ((5, 0), 10));
        assert_eq!(asked.len(), 19);
        q.push(&clause(10, 1, 0, true));
        assert_eq!(q.held(), (6, 1));
    }

    #[test]
    fn unpick_gives_the_turn_back() {
        let mut q = Queues::new(Plan::unit(2));
        for id in 0..6 {
            q.push(&clause(id, 10 - id, 0, false));
        }
        let mut seen = std::collections::HashSet::new();
        let mut live = |c| seen.insert(c);
        assert_eq!(q.pick(&mut live), Some(5));
        assert_eq!(q.pick(&mut live), Some(4));
        q.unpick();
        assert_eq!(q.pick(&mut live), Some(3));
        assert_eq!(q.pick(&mut live), Some(0));
    }
}
