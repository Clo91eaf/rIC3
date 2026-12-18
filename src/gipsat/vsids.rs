use super::{DagCnfSolver, cdb::CREF_NONE};
use giputils::{OptionU32, gvec::Gvec};
use logicrs::{Lbool, Lit, LitVec, Var, VarMap};
use rand::RngExt;
use std::ops::{Index, MulAssign};

#[derive(Default, Clone)]
pub struct BinaryHeap {
    heap: Gvec<Var>,
    pos: VarMap<OptionU32>,
}

impl BinaryHeap {
    #[inline]
    fn extend_to(&mut self, var: Var) {
        self.pos.extend_to(var);
    }

    #[inline]
    pub fn clear(&mut self) {
        for v in self.heap.iter() {
            self.pos[*v] = OptionU32::NONE;
        }
        self.heap.clear();
    }

    #[inline]
    fn up(&mut self, v: Var, activity: &VarMap<f64>) {
        let mut idx = match self.pos[v] {
            OptionU32::NONE => return,
            idx => *idx,
        };
        while idx != 0 {
            let pidx = (idx - 1) >> 1;
            if activity[self.heap[pidx]] >= activity[v] {
                break;
            }
            self.heap[idx] = self.heap[pidx];
            *self.pos[self.heap[idx]] = idx;
            idx = pidx;
        }
        self.heap[idx] = v;
        *self.pos[v] = idx;
    }

    #[inline]
    fn down(&mut self, mut idx: u32, activity: &VarMap<f64>) {
        let v = self.heap[idx];
        loop {
            let left = (idx << 1) + 1;
            if left >= self.heap.len() as u32 {
                break;
            }
            let right = left + 1;
            let child = if right < self.heap.len() as u32
                && activity[self.heap[right]] > activity[self.heap[left]]
            {
                right
            } else {
                left
            };
            if activity[v] >= activity[self.heap[child]] {
                break;
            }
            self.heap[idx] = self.heap[child];
            *self.pos[self.heap[idx]] = idx;
            idx = child;
        }
        self.heap[idx] = v;
        *self.pos[v] = idx;
    }

    #[inline]
    pub fn push(&mut self, var: Var, activity: &VarMap<f64>) {
        if self.pos[var].is_some() {
            return;
        }
        let idx = self.heap.len() as u32;
        self.heap.push(var);
        *self.pos[var] = idx;
        self.up(var, activity);
    }

    #[inline]
    pub fn pop(&mut self, activity: &VarMap<f64>) -> Option<Var> {
        if self.heap.is_empty() {
            return None;
        }
        let value = self.heap[0u32];
        self.heap[0u32] = self.heap[self.heap.len() - 1];
        *self.pos[self.heap[0u32]] = 0;
        self.pos[value] = OptionU32::NONE;
        self.heap.pop();
        if self.heap.len() > 1 {
            self.down(0, activity);
        }
        Some(value)
    }
}

#[derive(Clone)]
pub struct Activity {
    scores: VarMap<f64>,
    act_inc: f64,
    bucket_heap: BinaryHeap,
    unranked: u32,
}

impl Index<Var> for Activity {
    type Output = f64;

    #[inline]
    fn index(&self, index: Var) -> &Self::Output {
        &self.scores[index]
    }
}

impl Activity {
    #[inline]
    pub fn extend_to(&mut self, var: Var) {
        self.scores.extend_to(var);
        self.bucket_heap.extend_to(var);
    }

    #[inline]
    fn bucket(&self, var: Var) -> u32 {
        // A literal reserves one bit for polarity, so heap positions use at
        // most 31 bits. NONE has width 32 and clamps to the unranked bucket.
        let pos = *self.bucket_heap.pos[var];
        (u32::BITS - pos.leading_zeros()).min(self.unranked)
    }

    #[inline]
    pub fn bump(&mut self, var: Var) {
        self.scores[var] += self.act_inc;
        if self.bucket_heap.pos[var].is_none() {
            // Insertion already sifts the new variable up to its final rank.
            self.bucket_heap.push(var, &self.scores);
            let last = self.bucket_heap.heap.len() - 1;
            self.unranked = usize::BITS - last.leading_zeros() + 1;
        } else {
            self.bucket_heap.up(var, &self.scores);
        }
        if self.scores[var] > 1e100 {
            self.scores.iter_mut().for_each(|a| a.mul_assign(1e-100));
            self.act_inc *= 1e-100;
        }
    }

    const DECAY: f64 = 0.95;

    #[inline]
    pub fn decay(&mut self) {
        self.act_inc *= 1.0 / Self::DECAY
    }

    #[allow(unused)]
    pub fn sort_by_activity(&self, cube: &mut LitVec, ascending: bool) {
        if ascending {
            cube.sort_by(|a, b| self.scores[*a].partial_cmp(&self.scores[*b]).unwrap());
        } else {
            cube.sort_by(|a, b| self.scores[*b].partial_cmp(&self.scores[*a]).unwrap());
        }
    }
}

impl Default for Activity {
    fn default() -> Self {
        Self {
            act_inc: 1.0,
            scores: Default::default(),
            bucket_heap: Default::default(),
            unranked: 0,
        }
    }
}

#[derive(Clone)]
pub struct Vsids {
    pub activity: Activity,
    pub heap: BinaryHeap,
    pub bucket: Bucket,
    pub enable_bucket: bool,
}

impl Vsids {
    #[inline]
    pub fn extend_to(&mut self, var: Var) {
        self.heap.extend_to(var);
        self.activity.extend_to(var);
        self.bucket.extend_to(var);
    }

    #[inline]
    pub fn push(&mut self, var: Var) {
        if self.enable_bucket {
            return self.bucket.push(var, &self.activity);
        }
        self.heap.push(var, &self.activity.scores)
    }

    #[inline]
    pub fn pop(&mut self) -> Option<Var> {
        if self.enable_bucket {
            return self.bucket.pop();
        }
        self.heap.pop(&self.activity.scores)
    }

    #[inline]
    pub fn bump(&mut self, var: Var) {
        self.activity.bump(var);
        if !self.enable_bucket {
            self.heap.up(var, &self.activity.scores);
        }
        self.bucket
            .buckets
            .extend_to(self.activity.unranked as usize + 1);
    }

    #[inline]
    pub fn decay(&mut self) {
        self.activity.decay();
    }
}

impl Default for Vsids {
    fn default() -> Self {
        Self {
            activity: Default::default(),
            heap: Default::default(),
            bucket: Bucket::new(),
            enable_bucket: true,
        }
    }
}

#[derive(Clone)]
pub struct Bucket {
    buckets: Gvec<Gvec<Var>>,
    // A local SAT query often leaves most candidates in the queue. Keep
    // one byte per variable and invalidate the whole queue on a new round.
    queued_at: VarMap<u8>,
    round: u8,
    head: u32,
}

impl Bucket {
    #[inline]
    pub fn new() -> Self {
        let mut buckets: Gvec<_> = Gvec::new();
        buckets.extend_to(10);
        Self {
            buckets,
            queued_at: Default::default(),
            round: 1,
            head: Default::default(),
        }
    }

    #[inline]
    pub fn extend_to(&mut self, var: Var) {
        self.queued_at.extend_to(var);
    }

    #[inline]
    pub fn push(&mut self, var: Var, activity: &Activity) {
        if self.queued_at[var] == self.round {
            return;
        }
        let bucket = activity.bucket(var);
        if self.head > bucket {
            self.head = bucket;
        }
        self.buckets[bucket].push(var);
        self.queued_at[var] = self.round;
    }

    #[inline]
    pub fn pop(&mut self) -> Option<Var> {
        while self.head < self.buckets.len() as u32 {
            if !self.buckets[self.head].is_empty() {
                let var = self.buckets[self.head].pop().unwrap();
                self.queued_at[var] = 0;
                return Some(var);
            }
            self.head += 1;
        }
        None
    }

    #[inline]
    pub fn clear(&mut self) {
        for b in self.buckets.iter_mut().skip(self.head as usize) {
            b.clear();
        }
        self.head = 0;
        // Zero denotes an absent variable, including newly allocated ones.
        self.round = self.round.wrapping_add(1);
        if self.round == 0 {
            self.queued_at.fill(0);
            self.round = 1;
        }
    }
}

impl DagCnfSolver {
    #[inline]
    pub fn decide(&mut self) -> bool {
        while let Some(decide) = self.vsids.pop() {
            if self.domain.v(decide.lit()).is_none() {
                let decide = if !self.cfg.phase_saving || self.phase_saving[decide].is_none() {
                    Lit::new(decide, self.rng.random_bool(0.5))
                } else {
                    Lit::new(decide, self.phase_saving[decide] != Lbool::FALSE)
                };
                self.pos_in_trail.push(self.trail.len() as u32);
                self.assign(decide, CREF_NONE);
                return true;
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bucket_order_survives_partial_drains_and_round_wraparound() {
        let mut vsids = Vsids::default();
        let vars: Vec<_> = (1..=64).map(Var::new).collect();
        vsids.extend_to(vars[31]);
        // Leave a mark untouched until its round number would be reused.
        vsids.push(vars[0]);
        for _ in 0..255 {
            vsids.bucket.clear();
        }
        vsids.push(vars[0]);
        assert_eq!(vsids.pop(), Some(vars[0]));
        assert_eq!(vsids.pop(), None);
        vsids.push(vars[0]);
        assert_eq!(vsids.pop(), Some(vars[0]));

        for step in 0..600 {
            vsids.bucket.clear();
            let count = if step < 250 { 32 } else { 64 };
            vsids.extend_to(vars[count - 1]);
            let mut expected = Vec::new();
            for i in 0..count {
                let v = vars[(step + i * 13) % count];
                if i % 3 == 0 {
                    vsids.bump(v);
                }
                let rank = vsids.activity.bucket(v);
                vsids.push(v);
                vsids.push(v);
                expected.push((rank, i, v));
            }
            // Priority is fixed at insertion, with LIFO order within a rank.
            expected.sort_by_key(|&(rank, i, _)| (rank, std::cmp::Reverse(i)));
            for &(_, _, v) in expected.iter().take(step % (count + 1)) {
                assert_eq!(vsids.pop(), Some(v));
            }
            if step % (count + 1) == count {
                assert_eq!(vsids.pop(), None);
            }
        }
    }

    #[test]
    fn unranked_bucket_follows_the_last_occupied_rank() {
        let mut vsids = Vsids::default();
        let unseen = Var::new(4098);
        vsids.extend_to(unseen);
        assert_eq!(vsids.activity.bucket(unseen), 0);
        for n in 1usize..=4097 {
            let v = Var::new(n);
            vsids.bump(v);
            // Equal scores leave the new variable at the end of the heap.
            let rank = n.next_power_of_two().ilog2();
            assert_eq!(vsids.activity.bucket(v), rank);
            assert_eq!(vsids.activity.bucket(unseen), rank + 1);
            vsids.push(v);
            vsids.push(unseen);
            assert_eq!(vsids.pop(), Some(v));
            assert_eq!(vsids.pop(), Some(unseen));
        }
    }

    #[test]
    fn bump_preserves_heap_and_bucket_ranks() {
        let mut vsids = Vsids::default();
        let vars = (1..=32).map(Var::new).collect::<Vec<_>>();
        vsids.extend_to(vars[31]);
        let mut seen = [false; 32];
        for round in 0..256 {
            let i = (round * 13 + round / 9) % vars.len();
            vsids.bump(vars[i]);
            vsids.decay();
            seen[i] = true;
            let activity = &vsids.activity;
            let heap = &activity.bucket_heap;
            let count = seen.iter().filter(|&&v| v).count();
            assert_eq!(heap.heap.len(), count);
            for (j, &v) in heap.heap.iter().enumerate() {
                assert_eq!(*heap.pos[v], j as u32);
                assert_eq!(activity.bucket(v), usize::BITS - j.leading_zeros());
                if j > 0 {
                    assert!(activity[heap.heap[(j - 1) / 2]] >= activity[v]);
                }
            }
            for (j, &v) in vars.iter().enumerate() {
                if !seen[j] {
                    assert_eq!(
                        activity.bucket(v),
                        usize::BITS - (count - 1).leading_zeros() + 1
                    );
                }
            }
        }
        for use_buckets in [true, false] {
            vsids.enable_bucket = use_buckets;
            for &v in &vars {
                vsids.push(v);
            }
            let mut last = None;
            for _ in &vars {
                let v = vsids.pop().unwrap();
                if let Some(prev) = last {
                    if use_buckets {
                        assert!(vsids.activity.bucket(prev) <= vsids.activity.bucket(v));
                    } else {
                        assert!(vsids.activity[prev] >= vsids.activity[v]);
                    }
                }
                last = Some(v);
            }
            assert!(vsids.pop().is_none());
        }
    }
}
