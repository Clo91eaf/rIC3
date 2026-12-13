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
    bucket_table: Gvec<u32>,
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
        match self.bucket_heap.pos[var] {
            OptionU32::NONE => self.bucket_table[self.bucket_table.len() - 1],
            b => self.bucket_table[*b],
        }
    }

    #[inline]
    pub fn bump(&mut self, var: Var) {
        self.scores[var] += self.act_inc;
        if self.bucket_heap.pos[var].is_none() {
            // Insertion already sifts the new variable up to its final rank.
            self.bucket_heap.push(var, &self.scores);
            let last = self.bucket_table.len() - 1;
            let b = usize::BITS - last.leading_zeros();
            *self.bucket_table.last_mut().unwrap() = b;
            self.bucket_table.push(b + 1);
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
        let mut bucket_table = Gvec::new();
        bucket_table.push(0);
        Self {
            act_inc: 1.0,
            scores: Default::default(),
            bucket_heap: Default::default(),
            bucket_table,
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
        self.bucket.buckets.extend_to(
            self.activity.bucket_table[self.activity.bucket_table.len() - 1] as usize + 1,
        );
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
    in_bucket: VarMap<bool>,
    head: u32,
}

impl Bucket {
    #[inline]
    pub fn new() -> Self {
        let mut buckets: Gvec<_> = Gvec::new();
        buckets.extend_to(10);
        Self {
            buckets,
            in_bucket: Default::default(),
            head: Default::default(),
        }
    }

    #[inline]
    pub fn extend_to(&mut self, var: Var) {
        self.in_bucket.extend_to(var);
    }

    #[inline]
    pub fn push(&mut self, var: Var, activity: &Activity) {
        if self.in_bucket[var] {
            return;
        }
        let bucket = activity.bucket(var);
        if self.head > bucket {
            self.head = bucket;
        }
        self.buckets[bucket].push(var);
        self.in_bucket[var] = true;
    }

    #[inline]
    pub fn pop(&mut self) -> Option<Var> {
        while self.head < self.buckets.len() as u32 {
            if !self.buckets[self.head].is_empty() {
                let var = self.buckets[self.head].pop().unwrap();
                self.in_bucket[var] = false;
                return Some(var);
            }
            self.head += 1;
        }
        None
    }

    #[inline]
    pub fn clear(&mut self) {
        while self.head < self.buckets.len() as u32 {
            while let Some(var) = self.buckets[self.head].pop() {
                self.in_bucket[var] = false;
            }
            self.head += 1;
        }
        for b in self.buckets.iter_mut() {
            b.clear();
        }
        self.head = 0;
    }
}

impl DagCnfSolver {
    #[inline]
    pub fn decide(&mut self) -> bool {
        while let Some(decide) = self.vsids.pop() {
            if self.value.v(decide.lit()).is_none() {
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
