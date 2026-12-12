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

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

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
            _ => None,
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
            "rnd" => Some(Crit::Rnd),
            _ => Class::named(name).map(Crit::Is),
        }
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
        }
    }
}

type Key = [u32; MAX_CRITS];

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
        let value = |(c, largest): (Crit, bool)| {
            let v = f.value(c, seed);
            if largest { u32::MAX - v } else { v }
        };
        match self {
            Heap::Fifo(l) => l.push_back(f.id),
            Heap::One(h) => h.push(Reverse((value(q.order[0]), f.id))),
            Heap::Many(h) => {
                let mut key = [0; MAX_CRITS];
                for (k, &c) in key.iter_mut().zip(q.order()) {
                    *k = value(c);
                }
                h.push(Reverse((key, f.id)));
            }
        }
    }

    fn pop(&mut self) -> Option<u32> {
        match self {
            Heap::Fifo(l) => l.pop_front(),
            Heap::One(h) => h.pop().map(|Reverse((_, id))| id),
            Heap::Many(h) => h.pop().map(|Reverse((_, id))| id),
        }
    }
}

/// The queues of a plan, filled.
pub struct Queues {
    plan: Plan,
    heaps: Vec<Heap>,
    /// Picks of one round: the sum of those of the queues.
    total: u64,
    /// Picks made so far.
    picks: u64,
    /// With `random`, the state of the generator that draws the queues.
    draws: u64,
}

impl Queues {
    pub fn new(plan: Plan) -> Self {
        let heaps = plan.queues().iter().map(Heap::new).collect();
        let total = plan.queues().iter().map(|q| q.picks as u64).sum();
        Queues { plan, heaps, total, picks: 0, draws: mix(plan.seed as u64) }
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
        taken
    }

    /// The next clause for which `live` holds (entries for which it fails
    /// are dropped): from the queue whose turn it is (or that is drawn)
    /// or, when it has none left, from the queue of the next pick, and so
    /// on for one round.
    pub fn pick(&mut self, mut live: impl FnMut(u32) -> bool) -> Option<u32> {
        if self.plan.random {
            self.picks = draw(&mut self.draws) % self.total;
        }
        let mut left = self.total;
        while left > 0 {
            let (q, rest) = self.queue_of(self.picks % self.total);
            self.picks += 1;
            left -= 1;
            while let Some(c) = self.heaps[q].pop() {
                if live(c) {
                    return Some(c);
                }
            }
            // its other picks of this round pass their turn too
            let skip = (rest - 1).min(left);
            self.picks += skip;
            left -= skip;
        }
        None
    }

    /// The last pick does not count.
    pub fn unpick(&mut self) {
        self.picks -= 1;
    }

    /// The queue of pick `part` of a round, and its picks from there to the
    /// end of its turn.
    fn queue_of(&self, mut part: u64) -> (usize, u64) {
        for (i, q) in self.plan.queues().iter().enumerate() {
            if part < q.picks as u64 {
                return (i, q.picks as u64 - part);
            }
            part -= q.picks as u64;
        }
        unreachable!("a pick of a round is in one of its queues")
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
        let f = |lits, plits, vars| Features { lits, plits, vars, ..Features::default() };
        let is =
            |x: Features| [Class::Neg, Class::Pos, Class::Unit, Class::Ground, Class::Horn].map(|c| x.is(c));
        assert_eq!(is(f(1, 0, 0)), [true, false, true, true, true]);
        assert_eq!(is(f(1, 1, 2)), [false, true, true, false, true]);
        assert_eq!(is(f(3, 2, 1)), [false, false, false, false, false]);
        assert_eq!(is(f(2, 2, 0)), [false, true, false, true, false]);
        assert!(Features { goal: true, ..f(1, 1, 1) }.is(Class::Goal) && !f(1, 1, 1).is(Class::Goal));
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
