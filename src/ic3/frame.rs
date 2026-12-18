use super::{IC3, proofoblig::ProofObligation};
use crate::transys::TransysCtx;
use derive_more::{Deref, DerefMut, IntoIterator};
use giputils::hash::GHashSet;
use giputils::ptr::Grc;
use logicrs::{Lit, LitOrdVec, LitSet, LitVec, Var, satif::Satif};
use std::{fmt::Write, ops::Index, sync::Arc};

#[derive(Clone, Deref, DerefMut)]
pub struct FrameLemma {
    #[deref]
    #[deref_mut]
    lemma: LitOrdVec,
    pub po: Option<ProofObligation>,
    pub(crate) witness: Option<Arc<[u64]>>,
}

impl FrameLemma {
    #[inline]
    fn new(lemma: LitOrdVec, po: Option<ProofObligation>) -> Self {
        Self {
            lemma,
            po,
            witness: None,
        }
    }
}

#[derive(Default, Clone, Deref, DerefMut, IntoIterator)]
pub struct Frame {
    #[deref]
    #[deref_mut]
    #[into_iterator]
    lemmas: Vec<FrameLemma>,
    watched: bool,
}

impl Frame {
    pub fn new() -> Self {
        Self::default()
    }

    // Look for two other cubes sharing all but the same one literal.
    // Nearby variable numbers are only a hint that the differing bits
    // belong to one word. Limit the scan on large frames.
    pub(super) fn repeats_bit_pattern(&self, core: &LitVec) -> bool {
        if core.len() < 8 || self.len() < 2 {
            return false;
        }
        let cube = LitOrdVec::new(core.clone());
        let mut pivot = None;
        for other in self.iter().rev().take(128) {
            if other.len() != cube.len() {
                continue;
            }
            let mut missing = cube
                .iter()
                .copied()
                .filter(|x| other.binary_search(x).is_err());
            let Some(x) = missing.next() else { continue };
            if missing.next().is_some() || pivot.is_some_and(|p| p != x) {
                continue;
            }
            let Some(&y) = other.iter().find(|y| cube.binary_search(y).is_err()) else {
                continue;
            };
            if x.polarity() == y.polarity()
                && usize::from(x.var()).abs_diff(usize::from(y.var())) <= 32
            {
                if pivot.is_some() {
                    return true;
                }
                pivot = Some(x);
            }
        }
        false
    }
}

pub struct Frames {
    frames: Vec<Frame>,
    pub inf: Frame,
    pub early: usize,
    tmp_lit_set: LitSet,
}

impl Frames {
    pub fn new(ts: &Grc<TransysCtx>) -> Self {
        let mut tmp_lit_set = LitSet::new();
        tmp_lit_set.extend_to(ts.max_latch);
        Self {
            frames: Default::default(),
            inf: Default::default(),
            early: 1,
            tmp_lit_set,
        }
    }

    // A failed push has a predecessor in this frame. Record both polarities
    // separately since a local SAT model may leave a latch unassigned.
    // Cloning a frame for the sorted worklist shares the packed assignment.
    pub(super) fn remember(
        &mut self,
        i: usize,
        j: usize,
        max: Var,
        model: impl Iterator<Item = Lit>,
    ) {
        let mut bits = vec![0u64; usize::from(max) / 32 + 1];
        for l in model {
            if l.var() <= max {
                let k = u32::from(l) as usize;
                bits[k / 64] |= 1 << (k % 64);
            }
        }
        self.frames[i].watched = true;
        self.frames[i][j].witness = Some(bits.into());
    }

    // Keep the witness only if a known literal satisfies the new clause.
    // An unknown value causes a fresh query, just like a refuted witness.
    fn invalidate(&mut self, i: usize, clause: &[Lit]) {
        if !self.frames[i].watched {
            return;
        }
        let mut any = false;
        for lemma in self.frames[i].iter_mut() {
            if let Some(bits) = &lemma.witness {
                if clause.iter().any(|&l| {
                    let k = u32::from(l) as usize;
                    bits.get(k / 64).is_some_and(|x| x & (1 << (k % 64)) != 0)
                }) {
                    any = true;
                } else {
                    lemma.witness = None;
                }
            }
        }
        self.frames[i].watched = any;
    }

    pub fn len(&self) -> usize {
        self.frames.len()
    }

    pub fn last(&self) -> &Frame {
        self.frames.last().unwrap()
    }

    pub fn extend(&mut self) {
        self.frames.push(Frame::new());
    }

    pub fn extend_to(&mut self, var: Var) {
        self.tmp_lit_set.extend_to(var);
    }

    // Borrow the frame's membership table for one operation on state
    // literals. Release the marks before another query or nested MIC.
    pub(super) fn with_lits<T>(&mut self, lits: &[Lit], f: impl FnOnce(&LitSet) -> T) -> T {
        for &l in lits {
            self.tmp_lit_set.insert(l);
        }
        let result = f(&self.tmp_lit_set);
        self.tmp_lit_set.clear();
        result
    }

    /// Check whether `lemma` is already syntactically subsumed by an existing lemma.
    ///
    /// If `frame` is `Some(i)`, search delta frames `i..` and then the infinite frame.
    /// If `frame` is `None`, search only the infinite frame.
    /// Returns the matched frame index (`None` for the infinite frame) together
    /// with a mutable reference to the matched lemma's proof obligation.
    #[inline]
    pub fn trivial_contained<'a>(
        &'a mut self,
        frame: Option<usize>,
        lemma: &LitOrdVec,
    ) -> Option<(Option<usize>, &'a mut Option<ProofObligation>)> {
        for l in lemma.iter() {
            self.tmp_lit_set.insert(*l);
        }
        if let Some(frame) = frame {
            for (i, fi) in self.frames.iter_mut().enumerate().skip(frame) {
                for j in 0..fi.len() {
                    if fi[j].lemma.subsume_set(lemma, &self.tmp_lit_set) {
                        self.tmp_lit_set.clear();
                        return Some((Some(i), &mut fi[j].po));
                    }
                }
            }
        }
        for j in 0..self.inf.len() {
            if self.inf[j].lemma.subsume_set(lemma, &self.tmp_lit_set) {
                self.tmp_lit_set.clear();
                return Some((None, &mut self.inf[j].po));
            }
        }
        self.tmp_lit_set.clear();
        None
    }

    pub fn parent_lemma(&self, lemma: &[Lit], frame: usize) -> Option<LitOrdVec> {
        if frame == 1 {
            return None;
        }
        let lemma = LitOrdVec::new(LitVec::from(lemma));
        for c in self.frames[frame - 1].iter() {
            if c.subsume(&lemma) {
                return Some(c.lemma.clone());
            }
        }
        None
    }

    pub fn _parent_lemmas(&self, lemma: &LitOrdVec, frame: usize) -> Vec<LitOrdVec> {
        let mut res = Vec::new();
        if frame == 1 {
            return res;
        }
        for c in self.frames[frame - 1].iter() {
            if c.subsume(lemma) {
                res.push(c.lemma.clone());
            }
        }
        res
    }

    #[allow(unused)]
    pub fn similar(&self, cube: &[Lit], frame: usize) -> Vec<LitVec> {
        let cube_set: GHashSet<Lit> = GHashSet::from_iter(cube.iter().copied());
        let mut res = GHashSet::new();
        for frame in self.frames[frame..].iter() {
            for lemma in frame.iter() {
                let sec: LitVec = lemma
                    .iter()
                    .filter(|l| cube_set.contains(l))
                    .copied()
                    .collect();
                if sec.len() != cube.len() && sec.len() * 2 >= cube.len() {
                    res.insert(sec);
                }
            }
        }
        let mut res = Vec::from_iter(res);
        res.sort_by_key(|x| x.len());
        res.reverse();
        if res.len() > 3 {
            res.truncate(3);
        }
        res
    }

    pub fn clear_po(&mut self) {
        for f in self.frames.iter_mut() {
            for l in f.iter_mut() {
                l.po = None;
            }
        }
    }

    #[inline]
    pub fn statistic(&self, compact: bool) -> String {
        const COMPACT_FRAME_LIMIT: usize = 50;
        let mut s = String::new();
        let total = self.frames.len() + 1;
        write!(s, "frames [{total}]: ").unwrap();
        let frames_iter: Box<dyn Iterator<Item = &Frame>> =
            if compact && total > COMPACT_FRAME_LIMIT {
                s.push_str("... ");
                Box::new(self.frames.iter().skip(total - COMPACT_FRAME_LIMIT))
            } else {
                Box::new(self.frames.iter())
            };
        for f in frames_iter {
            write!(s, "{} ", f.len()).unwrap();
        }
        write!(s, "{} ", self.inf.len()).unwrap();
        s
    }
}

impl Index<usize> for Frames {
    type Output = Frame;

    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        &self.frames[index]
    }
}

impl IC3 {
    #[inline]
    pub(super) fn add_lemma(
        &mut self,
        frame: usize,
        lemma: LitVec,
        contained_check: bool,
        po: Option<ProofObligation>,
    ) -> bool {
        let lemma = LitOrdVec::new(lemma);
        if frame == 0 {
            assert_eq!(self.frame.len(), 1);
            if self.level() == frame
                && let Some(predprop) = self.predprop.as_mut()
            {
                predprop.add_lemma(&lemma);
            }
            self.solvers[0].add_clause(&!lemma.as_litvec());
            self.frame.frames[0].push(FrameLemma::new(lemma, po));
            return false;
        }
        if contained_check && self.frame.trivial_contained(Some(frame), &lemma).is_some() {
            return false;
        }
        let mut begin = None;
        let mut inv_found = false;
        'fl: for i in (1..=frame).rev() {
            let mut j = 0;
            while j < self.frame[i].len() {
                let l = &self.frame[i][j];
                if begin.is_none() && l.subsume(&lemma) {
                    if l.eq(&lemma) {
                        self.frame.frames[i].swap_remove(j);
                        let clause = !lemma.as_litvec();
                        for k in i + 1..=frame {
                            self.solvers[k].add_clause(&clause);
                            self.frame.invalidate(k, &clause);
                        }
                        if self.level() == frame
                            && let Some(predprop) = self.predprop.as_mut()
                        {
                            predprop.add_lemma(&lemma);
                        }
                        self.frame.frames[frame].push(FrameLemma::new(lemma, po));
                        self.frame.early = self.frame.early.min(i + 1);
                        return self.frame[i].is_empty();
                    } else {
                        begin = Some(i + 1);
                        break 'fl;
                    }
                }
                if lemma.subsume(l) {
                    let _remove = self.frame.frames[i].swap_remove(j);
                    // self.solvers[i].remove_lemma(&remove);
                    continue;
                }
                j += 1;
            }
            if i != frame && self.frame[i].is_empty() {
                inv_found = true;
            }
        }
        let clause = !lemma.as_litvec();
        let begin = begin.unwrap_or(1);
        for i in begin..=frame {
            self.solvers[i].add_clause(&clause);
            self.frame.invalidate(i, &clause);
        }
        if self.level() == frame
            && let Some(predprop) = self.predprop.as_mut()
        {
            predprop.add_lemma(&lemma);
        }
        self.frame.frames[frame].push(FrameLemma::new(lemma, po));
        self.frame.early = self.frame.early.min(begin);
        inv_found
    }

    pub(super) fn add_inf_lemma(&mut self, lemma: LitVec) {
        let restored = !lemma.filter_map(|l| self.rst.try_restore(l));
        self.tracer.trace_lemma(&restored, None);
        let lemma = LitOrdVec::new(lemma);
        assert!(self.frame.trivial_contained(None, &lemma).is_none());
        let lastf = self.frame.frames.last_mut().unwrap();
        let olen = lastf.len();
        lastf.retain(|l| !l.eq(&lemma));
        assert_eq!(lastf.len() + 1, olen);
        let clause = !lemma.as_litvec();
        self.inf_solver.add_clause(&clause);
        self.frame.inf.push(FrameLemma::new(lemma, None));
    }

    pub fn inner_invariant(&mut self) -> Vec<LitVec> {
        let mut invariants: Vec<_> = self
            .frame
            .inf
            .iter()
            .map(|c| c.as_litvec().clone())
            .collect();
        if let Some(invariant) = self.frame.frames.iter().position(|frame| frame.is_empty()) {
            for i in invariant..self.frame.len() {
                for cube in self.frame[i].iter() {
                    invariants.push(cube.as_litvec().clone());
                }
            }
            invariants
        } else {
            self.propagate_to_inf2();
            self.frame
                .inf
                .iter()
                .map(|c| c.as_litvec().clone())
                .collect()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_bits_must_change_the_same_literal_twice() {
        let core = LitVec::from_iter([8, 3, 7, 4, 5, 6, 1, 2].map(Lit::from));
        let replace = |index: usize, value: i32| {
            let mut v = core.clone();
            v[index] = Lit::from(value);
            FrameLemma::new(LitOrdVec::new(v), None)
        };
        let mut f = Frame::new();
        f.push(replace(0, 9));
        assert!(!f.repeats_bit_pattern(&core));
        f.push(replace(0, -10));
        f.push(replace(0, 41));
        f.push(replace(0, 8));
        assert!(!f.repeats_bit_pattern(&core));
        f.push(replace(1, 11));
        assert!(!f.repeats_bit_pattern(&core));
        f.pop();
        f.push(replace(0, 40));
        assert!(f.repeats_bit_pattern(&core));
    }

    #[test]
    fn short_cores_still_try_literal_deletion() {
        let mut f = Frame::new();
        for bit in [8, 9] {
            let v = LitVec::from_iter([1, 2, 3, 4, 5, 6, bit].map(Lit::from));
            f.push(FrameLemma::new(LitOrdVec::new(v), None));
        }
        let short = LitVec::from_iter((1..=7).map(Lit::from));
        assert!(!f.repeats_bit_pattern(&short));
    }

    #[test]
    fn new_clause_must_be_satisfied_by_a_known_literal() {
        let mut frames = Frames {
            frames: vec![Frame::new(), Frame::new()],
            inf: Frame::new(),
            early: 1,
            tmp_lit_set: LitSet::new(),
        };
        let (x, y, z) = (Lit::from(1i32), Lit::from(32i32), Lit::from(33i32));
        for i in 0..2 {
            frames.frames[i].push(FrameLemma::new(LitOrdVec::new(x.cube()), None));
            frames.remember(i, 0, z.var(), [x, !y].into_iter());
        }
        frames.invalidate(1, &[!x, !y]);
        assert!(frames[1][0].witness.is_some());
        frames.invalidate(1, &[!x, y]);
        assert!(frames[1][0].witness.is_none());
        assert!(frames[0][0].witness.is_some());
        frames.invalidate(0, &[z]);
        assert!(frames[0][0].witness.is_none());
    }
}
