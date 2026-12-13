//! An independent reverse-unit-propagation (RUP) checker.
//!
//! This is the trusted propositional core of a certificate: it only ever
//! adds a lemma after checking, by unit propagation alone, that the lemma
//! follows from the clauses it already holds. A refutation is accepted when
//! unit propagation over the original clauses and the verified lemmas
//! derives a conflict. Lemmas that fail the check are simply not used.
//!
//! The lemmas are proposed by a small conflict-driven solver in this file,
//! which is not part of the trusted core.

pub struct Rup {
    clauses: Vec<Vec<i32>>,
    watches: Vec<Vec<u32>>,
    assign: Vec<i8>,
    trail: Vec<i32>,
    qhead: usize,
    pub inconsistent: bool,
}

fn idx(l: i32) -> usize {
    ((l.unsigned_abs() as usize) << 1) | (l < 0) as usize
}

impl Rup {
    pub fn new() -> Self {
        Rup {
            clauses: Vec::new(),
            watches: Vec::new(),
            assign: Vec::new(),
            trail: Vec::new(),
            qhead: 0,
            inconsistent: false,
        }
    }

    fn grow(&mut self, l: i32) {
        let v = l.unsigned_abs() as usize;
        if v >= self.assign.len() {
            self.assign.resize(v + 1, 0);
            self.watches.resize((v + 1) << 1, Vec::new());
        }
    }

    fn value(&self, l: i32) -> i8 {
        let a = self.assign[l.unsigned_abs() as usize];
        if l < 0 { -a } else { a }
    }

    fn enqueue(&mut self, l: i32) {
        self.assign[l.unsigned_abs() as usize] = if l < 0 { -1 } else { 1 };
        self.trail.push(l);
    }

    /// Unit propagation; returns true on conflict.
    fn propagate(&mut self) -> bool {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let fl = -p; // this literal just became false
            let mut ws = std::mem::take(&mut self.watches[idx(fl)]);
            let mut i = 0;
            let mut conflict = false;
            while i < ws.len() {
                let ci = ws[i] as usize;
                // make the false literal the second watch
                if self.clauses[ci][0] == fl {
                    self.clauses[ci].swap(0, 1);
                }
                let first = self.clauses[ci][0];
                if self.value(first) == 1 {
                    i += 1;
                    continue;
                }
                let mut moved = false;
                for k in 2..self.clauses[ci].len() {
                    let l = self.clauses[ci][k];
                    if self.value(l) != -1 {
                        self.clauses[ci].swap(1, k);
                        self.watches[idx(l)].push(ci as u32);
                        ws.swap_remove(i);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                if self.value(first) == -1 {
                    conflict = true;
                    break;
                }
                self.enqueue(first);
                i += 1;
            }
            self.watches[idx(fl)].append(&mut ws);
            if conflict {
                return true;
            }
        }
        false
    }

    fn backtrack(&mut self, to: usize) {
        while self.trail.len() > to {
            let l = self.trail.pop().unwrap();
            self.assign[l.unsigned_abs() as usize] = 0;
        }
        self.qhead = to;
    }

    /// Add a clause without checking it (an original clause, or a lemma
    /// that has just passed `is_rup`).
    pub fn add(&mut self, clause: &[i32]) {
        if self.inconsistent {
            return;
        }
        let mut c: Vec<i32> = clause.to_vec();
        c.sort_unstable();
        c.dedup();
        for &l in &c {
            self.grow(l);
        }
        if c.iter().any(|&l| self.value(l) == 1) {
            return; // satisfied at the root
        }
        c.retain(|&l| self.value(l) == 0); // drop literals false at the root
        match c.len() {
            0 => self.inconsistent = true,
            1 => {
                self.enqueue(c[0]);
                if self.propagate() {
                    self.inconsistent = true;
                }
            }
            _ => {
                let ci = self.clauses.len() as u32;
                self.watches[idx(c[0])].push(ci);
                self.watches[idx(c[1])].push(ci);
                self.clauses.push(c);
            }
        }
    }

    /// Does `clause` follow from the held clauses by unit propagation?
    pub fn is_rup(&mut self, clause: &[i32]) -> bool {
        if self.inconsistent {
            return true;
        }
        let mark = self.trail.len();
        let mut conflict = false;
        for &l in clause {
            self.grow(l);
            match self.value(l) {
                1 => {
                    conflict = true;
                    break;
                }
                0 => self.enqueue(-l),
                _ => {}
            }
        }
        if !conflict {
            conflict = self.propagate();
        }
        self.backtrack(mark);
        conflict
    }
}

/// A small conflict-driven solver that is used only to *propose* lemmas.
/// It is not trusted: every lemma it produces is re-checked by `Rup`.
struct Cdcl {
    cls: Vec<Vec<i32>>,
    watches: Vec<Vec<u32>>,
    val: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<i32>,
    lim: Vec<usize>,
    qhead: usize,
    act: Vec<f64>,
    inc: f64,
    seen: Vec<bool>,
    /// Variables by activity, the most active first (ties: the smallest),
    /// as a binary heap; `pos[v]` is the place of `v` in it, or `NOT_IN`.
    /// Assigned variables may stay in it, and are skipped when popped.
    heap: Vec<u32>,
    pos: Vec<u32>,
    /// The last value of each variable (phase saving): 1 or -1.
    phase: Vec<i8>,
}

const NO_REASON: u32 = u32::MAX;
const NOT_IN: u32 = u32::MAX;

impl Cdcl {
    fn value(&self, l: i32) -> i8 {
        let a = self.val[l.unsigned_abs() as usize];
        if l < 0 { -a } else { a }
    }

    fn enqueue(&mut self, l: i32, reason: u32) {
        let v = l.unsigned_abs() as usize;
        self.val[v] = if l < 0 { -1 } else { 1 };
        self.level[v] = self.lim.len() as u32;
        self.reason[v] = reason;
        self.trail.push(l);
    }

    /// Does `a` come before `b` in the decision order?
    fn before(&self, a: u32, b: u32) -> bool {
        let (x, y) = (self.act[a as usize], self.act[b as usize]);
        x > y || (x == y && a < b)
    }

    fn sift_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        while i > 0 {
            let up = (i - 1) / 2;
            if !self.before(v, self.heap[up]) {
                break;
            }
            self.heap[i] = self.heap[up];
            self.pos[self.heap[i] as usize] = i as u32;
            i = up;
        }
        self.heap[i] = v;
        self.pos[v as usize] = i as u32;
    }

    fn sift_down(&mut self, mut i: usize) {
        let v = self.heap[i];
        let n = self.heap.len();
        loop {
            let mut c = 2 * i + 1;
            if c >= n {
                break;
            }
            if c + 1 < n && self.before(self.heap[c + 1], self.heap[c]) {
                c += 1;
            }
            if !self.before(self.heap[c], v) {
                break;
            }
            self.heap[i] = self.heap[c];
            self.pos[self.heap[i] as usize] = i as u32;
            i = c;
        }
        self.heap[i] = v;
        self.pos[v as usize] = i as u32;
    }

    fn heap_insert(&mut self, v: u32) {
        if self.pos[v as usize] == NOT_IN {
            self.heap.push(v);
            self.sift_up(self.heap.len() - 1);
        }
    }

    /// The most active unassigned variable, or 0 if all are assigned.
    fn pick(&mut self) -> u32 {
        while let Some(&v) = self.heap.first() {
            let last = self.heap.pop().unwrap();
            self.pos[v as usize] = NOT_IN;
            if !self.heap.is_empty() {
                self.heap[0] = last;
                self.pos[last as usize] = 0;
                self.sift_down(0);
            }
            if self.val[v as usize] == 0 {
                return v;
            }
        }
        0
    }

    fn attach(&mut self, c: Vec<i32>) -> u32 {
        let ci = self.cls.len() as u32;
        self.watches[idx(c[0])].push(ci);
        self.watches[idx(c[1])].push(ci);
        self.cls.push(c);
        ci
    }

    fn propagate(&mut self) -> Option<u32> {
        while self.qhead < self.trail.len() {
            let fl = -self.trail[self.qhead];
            self.qhead += 1;
            let mut ws = std::mem::take(&mut self.watches[idx(fl)]);
            let mut i = 0;
            let mut conflict = None;
            while i < ws.len() {
                let ci = ws[i] as usize;
                if self.cls[ci][0] == fl {
                    self.cls[ci].swap(0, 1);
                }
                let first = self.cls[ci][0];
                if self.value(first) == 1 {
                    i += 1;
                    continue;
                }
                let mut moved = false;
                for k in 2..self.cls[ci].len() {
                    let l = self.cls[ci][k];
                    if self.value(l) != -1 {
                        self.cls[ci].swap(1, k);
                        self.watches[idx(l)].push(ci as u32);
                        ws.swap_remove(i);
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                if self.value(first) == -1 {
                    conflict = Some(ci as u32);
                    break;
                }
                self.enqueue(first, ci as u32);
                i += 1;
            }
            self.watches[idx(fl)].append(&mut ws);
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    fn backtrack(&mut self, level: usize) {
        if self.lim.len() <= level {
            return;
        }
        let to = self.lim[level];
        while self.trail.len() > to {
            let l = self.trail.pop().unwrap();
            self.val[l.unsigned_abs() as usize] = 0;
            self.phase[l.unsigned_abs() as usize] = if l < 0 { -1 } else { 1 };
            self.heap_insert(l.unsigned_abs());
        }
        self.qhead = to;
        self.lim.truncate(level);
    }

    /// First-UIP clause of a conflict, and the level to return to.
    fn analyze(&mut self, mut c: u32) -> (Vec<i32>, usize) {
        let cur = self.lim.len() as u32;
        let mut learnt = vec![0];
        let mut counter = 0;
        let mut p = 0;
        let mut i = self.trail.len();
        loop {
            for k in 0..self.cls[c as usize].len() {
                let q = self.cls[c as usize][k];
                let v = q.unsigned_abs() as usize;
                if q == p || self.seen[v] || self.level[v] == 0 {
                    continue;
                }
                self.seen[v] = true;
                self.act[v] += self.inc;
                if self.pos[v] != NOT_IN {
                    self.sift_up(self.pos[v] as usize);
                }
                if self.level[v] >= cur {
                    counter += 1;
                } else {
                    learnt.push(q);
                }
            }
            loop {
                i -= 1;
                if self.seen[self.trail[i].unsigned_abs() as usize] {
                    break;
                }
            }
            p = self.trail[i];
            self.seen[p.unsigned_abs() as usize] = false;
            counter -= 1;
            if counter == 0 {
                break;
            }
            c = self.reason[p.unsigned_abs() as usize];
        }
        learnt[0] = -p;
        let mut back = 0;
        for k in 1..learnt.len() {
            let v = learnt[k].unsigned_abs() as usize;
            self.seen[v] = false;
            if self.level[v] as usize > back {
                back = self.level[v] as usize;
                learnt.swap(1, k);
            }
        }
        self.inc *= 1.05;
        if self.inc > 1e100 {
            self.act.iter_mut().for_each(|a| *a *= 1e-100);
            self.inc *= 1e-100;
        }
        (learnt, back)
    }
}

/// Search for a refutation of `clauses`; on success return the learned
/// clauses in the order they were derived. `None` if the clauses were not
/// refuted within `max_conflicts` conflicts (or are satisfiable).
pub fn propose_lemmas(
    clauses: &[Vec<i32>],
    max_conflicts: usize,
    stop: &dyn Fn() -> bool,
) -> Option<Vec<Vec<i32>>> {
    let nvars = clauses.iter().flatten().map(|l| l.unsigned_abs() as usize).max().unwrap_or(0);
    let mut s = Cdcl {
        cls: Vec::new(),
        watches: vec![Vec::new(); (nvars + 1) << 1],
        val: vec![0; nvars + 1],
        level: vec![0; nvars + 1],
        reason: vec![NO_REASON; nvars + 1],
        trail: Vec::new(),
        lim: Vec::new(),
        qhead: 0,
        act: vec![0.0; nvars + 1],
        inc: 1.0,
        seen: vec![false; nvars + 1],
        // all activities are 0: in variable order, already a heap
        heap: (1..=nvars as u32).collect(),
        pos: (0..=nvars as u32).map(|v| if v == 0 { NOT_IN } else { v - 1 }).collect(),
        // positive first: about 3 times faster than negative on the
        // largest cores of a sample (SYN883-1, SYN885-1)
        phase: vec![1; nvars + 1],
    };
    let mut lemmas = Vec::new();
    for c in clauses {
        let mut c = c.clone();
        c.sort_unstable_by_key(|l| (l.abs(), *l));
        c.dedup();
        if c.windows(2).any(|w| w[0] == -w[1]) {
            continue;
        }
        match c.len() {
            0 => return Some(lemmas),
            1 => match s.value(c[0]) {
                -1 => return Some(lemmas),
                0 => s.enqueue(c[0], NO_REASON),
                _ => {}
            },
            _ => {
                s.attach(c);
            }
        }
    }
    let mut conflicts = 0;
    // the clock, every few conflicts and decisions
    let mut ticks = 0u32;
    loop {
        ticks = ticks.wrapping_add(1);
        if ticks.is_multiple_of(16) && stop() {
            return None;
        }
        if let Some(c) = s.propagate() {
            if s.lim.is_empty() {
                return Some(lemmas);
            }
            conflicts += 1;
            if conflicts > max_conflicts {
                return None;
            }
            let (learnt, back) = s.analyze(c);
            s.backtrack(back);
            lemmas.push(learnt.clone());
            if learnt.len() == 1 {
                s.enqueue(learnt[0], NO_REASON);
            } else {
                let l = learnt[0];
                let ci = s.attach(learnt);
                s.enqueue(l, ci);
            }
        } else {
            // decide: the most active unassigned variable, in its last phase
            let best = s.pick();
            if best == 0 {
                return None; // satisfiable
            }
            s.lim.push(s.trail.len());
            s.enqueue(s.phase[best as usize] as i32 * best as i32, NO_REASON);
        }
    }
}

/// Refute `clauses`, trusting only `Rup`. Returns the number of lemmas of
/// the checked refutation; `None` without one, or once `stop` says so.
pub fn refute(clauses: &[Vec<i32>], max_conflicts: usize, stop: &dyn Fn() -> bool) -> Option<usize> {
    let lemmas = propose_lemmas(clauses, max_conflicts, stop)?;
    let mut rup = Rup::new();
    for (k, c) in clauses.iter().enumerate() {
        // the clock, every few hundred clauses: there may be millions
        if k % 256 == 255 && stop() {
            return None;
        }
        rup.add(c);
    }
    let mut used = 0;
    for (k, l) in lemmas.iter().enumerate() {
        if rup.inconsistent {
            break;
        }
        if k % 16 == 15 && stop() {
            return None;
        }
        if rup.is_rup(l) {
            rup.add(l);
            used += 1;
        }
    }
    if rup.inconsistent { Some(used) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_valid_and_rejects_invalid() {
        let mut r = Rup::new();
        r.add(&[1, 2]);
        r.add(&[-1, 2]);
        assert!(r.is_rup(&[2]));
        assert!(!r.is_rup(&[1]));
        assert!(!r.is_rup(&[-2]));
        assert!(!r.inconsistent);
        r.add(&[2]);
        r.add(&[-2, 3]);
        assert!(r.is_rup(&[3]));
        r.add(&[-3]);
        assert!(r.inconsistent);
    }

    /// Past the deadline the check gives up, even while it reads the
    /// clauses: here the solver finds the conflict before it reads the
    /// clock.
    #[test]
    fn stops_while_reading_the_clauses() {
        let mut cs = vec![vec![1], vec![-1000]];
        cs.extend((1..1000).map(|v| vec![-v, v + 1]));
        assert_eq!(refute(&cs, 10, &|| false), Some(0));
        assert_eq!(refute(&cs, 10, &|| true), None);
    }

    #[test]
    fn satisfiable_set_is_not_refuted() {
        let mut r = Rup::new();
        r.add(&[1, 2, 3]);
        r.add(&[-1, -2]);
        r.add(&[-3, 1]);
        assert!(!r.inconsistent);
        assert!(!r.is_rup(&[]));
        assert!(!r.is_rup(&[1]));
    }

    #[test]
    fn refutes_pigeonhole() {
        // 4 pigeons, 3 holes: variable p*3+h+1
        let v = |p: i32, h: i32| p * 3 + h + 1;
        let mut cs: Vec<Vec<i32>> = (0..4).map(|p| (0..3).map(|h| v(p, h)).collect()).collect();
        for h in 0..3 {
            for p in 0..4 {
                for q in p + 1..4 {
                    cs.push(vec![-v(p, h), -v(q, h)]);
                }
            }
        }
        assert!(refute(&cs, 100_000, &|| false).is_some());
        cs.remove(0); // now satisfiable
        assert!(refute(&cs, 100_000, &|| false).is_none());
    }

    #[test]
    fn refutes_trivial_cases() {
        assert!(refute(&[vec![]], 10, &|| false).is_some());
        assert!(refute(&[vec![1], vec![-1]], 10, &|| false).is_some());
        assert!(refute(&[vec![1, -1]], 10, &|| false).is_none());
        assert!(refute(&[], 10, &|| false).is_none());
    }
}
