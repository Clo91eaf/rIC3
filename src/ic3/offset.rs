//! Learn a bounded difference between two words in a relational transition
//! system. Only a checked invariant over the original latches can escape.
use super::{IC3, IC3Config, sim::evaluate};
use crate::{
    BlProof, Engine, EngineBase, McResult,
    transys::{Transys, TransysIf, certify::Restore, unroll::TransysUnroll},
};
use cadical::CaDiCaL;
use logicrs::{Lit, Var, VarLMap, VarSymbols, satif::Satif};

const WIDTH: usize = 32;

struct Layout {
    valid: Lit,
    reset: Lit,
    pc: Vec<Lit>,
    words: Vec<Lit>,
}

impl Layout {
    fn detect(ts: &Transys) -> Option<Self> {
        if ts.init.len() != 2
            || ts.bad.len() != 1
            || !ts.constraint.is_empty()
            || !(128..=4096).contains(&ts.latch.len())
            || ts.input.len() < ts.latch.len()
            || ts.rel.num_var() > 200_000
        {
            return None;
        }
        let reset = ts
            .latch()
            .find(|&v| ts.init(v) == Some(Lit::FALSE) && ts.next(v.lit()) == Lit::TRUE)?
            .lit();
        let deps = ts.rel.fanins([ts.bad[0].var()]);
        if ts.input().any(|v| deps.contains(&v)) {
            return None;
        }
        let valid = ts
            .latch()
            .find(|&v| ts.init(v) == Some(Lit::FALSE) && v != reset.var() && deps.contains(&v))?
            .lit();
        let (pc, words): (Vec<_>, Vec<_>) = ts
            .latch()
            .map(|v| v.lit())
            .filter(|&x| x != valid && x != reset)
            .partition(|x| deps.contains(&x.var()));
        if !(2..=5).contains(&pc.len())
            || !words.len().is_multiple_of(WIDTH)
            || !(2..=127).contains(&(words.len() / WIDTH))
            || pc
                .iter()
                .chain(&words)
                .any(|&x| !ts.input.contains(&ts.next(x).var()))
        {
            return None;
        }
        Some(Self {
            reset,
            valid,
            pc,
            words,
        })
    }

    fn word(&self, j: usize) -> &[Lit] {
        &self.words[WIDTH * j..WIDTH * (j + 1)]
    }

    // Track data support in the original topological order. A separate
    // bit excludes every cone containing inputs or control latches.
    fn support(&self, ts: &Transys) -> Vec<u128> {
        let mut masks = vec![0; ts.rel.num_var()];
        for v in ts.input().chain(ts.latch()) {
            masks[usize::from(v)] = 1u128 << 127;
        }
        for (i, &l) in self.words.iter().enumerate() {
            masks[usize::from(l.var())] = 1 << (i / WIDTH);
        }
        for (v, _) in ts.rel.iter() {
            for &d in ts.rel.dep(v) {
                masks[usize::from(v)] |= masks[usize::from(d)];
            }
        }
        masks
    }

    // Lane j compares (base+j, base). Require the same singleton in
    // three batches, including a wraparound. This proposes a bound only.
    fn comparison(&self, ts: &Transys, masks: &[u128]) -> Option<(usize, usize, usize)> {
        let mut gates = vec![];
        let mut candidates = vec![];
        for (v, cs) in ts.rel.iter().skip(1) {
            let m = masks[usize::from(v)];
            if m >> 127 != 0 {
                continue;
            }
            if m.count_ones() == 2 && !cs.is_empty() {
                candidates.push((
                    v,
                    m.trailing_zeros() as usize,
                    127 - m.leading_zeros() as usize,
                ));
                if candidates.len() > 4096 {
                    return None;
                }
            }
            for c in cs {
                let (&last, lits) = c.as_slice().split_last()?;
                if last.polarity() {
                    gates.push((v, lits));
                }
            }
        }
        let mut vals = vec![0u64; ts.rel.num_var()];
        candidates.sort_unstable_by_key(|&(_, a, b)| (a, b));
        let mut budget = 8_000_000usize;
        for group in candidates.chunk_by(|a, b| a.1 == b.1 && a.2 == b.2) {
            let (_, a, b) = group[0];
            let mut patterns = vec![None; group.len()];
            for (batch, base) in [0u32, 0xf3c67a5e, u32::MAX - 2].into_iter().enumerate() {
                budget = budget.checked_sub(gates.len())?;
                for (j, &x) in self.word(b).iter().rev().enumerate() {
                    vals[usize::from(x.var())] = if base >> j & 1 != 0 { !0 } else { 0 };
                }
                for (j, &x) in self.word(a).iter().rev().enumerate() {
                    vals[usize::from(x.var())] = (0..64).fold(0u64, |bits, k| {
                        bits | (((base.wrapping_add(k) >> j) & 1) as u64) << k
                    });
                }
                evaluate(&gates, &mut vals);
                for (entry, &(v, _, _)) in patterns.iter_mut().zip(group) {
                    let value = vals[usize::from(v)];
                    if batch == 0 {
                        *entry = Some(value)
                    } else if *entry != Some(value) {
                        *entry = None;
                    }
                }
            }
            for value in patterns.into_iter().flatten() {
                let mask = if value.count_ones() == 63 {
                    !value
                } else {
                    value
                };
                let offset = mask.trailing_zeros() as usize;
                if mask.count_ones() == 1 && (2..32).contains(&offset) {
                    return Some((a, b, offset));
                }
            }
        }
        None
    }
}

fn mode(pc: &[Lit], index: usize) -> Vec<Lit> {
    pc.iter()
        .enumerate()
        .map(|(j, &l)| l.not_if(index >> j & 1 == 0))
        .collect()
}

struct Projection {
    x: usize,
    y: usize,
    bound: usize,
    active: Vec<usize>,
    widths: Vec<usize>,
}

impl Projection {
    fn discover(ts: &Transys, l: &Layout, stop: &impl Fn() -> bool) -> Option<Self> {
        let masks = l.support(ts);
        let (x, y, bound) = l.comparison(ts, &masks)?;
        let mut active = vec![];
        let mut sat = CaDiCaL::new();
        ts.load_trans(&mut sat, true);
        sat.add_clause(&[ts.next(l.valid)]);
        let mut sampled = vec![0u32; l.words.len() / WIDTH];
        let np: Vec<_> = l.pc.iter().map(|&p| ts.next(p)).collect();
        let mut starts = 0;
        // Sample one entry state per successor of control code zero.
        // Other locations with legal transitions need the lifted clauses.
        for i in 0..1 << l.pc.len() {
            let mut hyp = mode(&l.pc, i);
            hyp.extend([l.reset, l.valid]);
            let g = sat.new_var().lit();
            hyp.push(g);
            loop {
                if stop() {
                    return None;
                }
                if !sat.solve_limited(&hyp, 10000)? {
                    break;
                }
                if i != 0 {
                    active.push(i);
                    break;
                }
                starts += 1;
                for (w, v) in l.words.chunks_exact(WIDTH).zip(&mut sampled) {
                    for (j, &p) in w.iter().rev().enumerate() {
                        if sat.sat_value(ts.next(p))? {
                            *v |= 1 << j;
                        }
                    }
                }
                let mut block = vec![!g];
                for &p in &np {
                    block.push(p.not_if(sat.sat_value(p)?));
                }
                sat.add_clause(&block);
            }
            sat.add_clause(&[!g]);
        }
        if active.is_empty() || starts == 0 {
            return None;
        }
        // Keep a common width for words used in the same state test.
        // Do not truncate words that already look wide on entry.
        let mut widths: Vec<usize> = sampled
            .into_iter()
            .map(|val| {
                let bits = WIDTH - val.leading_zeros() as usize;
                if bits > 8 { WIDTH } else { bits.max(2) }
            })
            .collect();
        for _ in 0..8 {
            let mut changed = false;
            for &m in &masks {
                if m >> 127 != 0 || m.count_ones() < 2 {
                    continue;
                }
                let mut mask = m;
                let mut max = 0;
                while mask != 0 {
                    let j = mask.trailing_zeros() as usize;
                    max = max.max(widths[j]);
                    mask &= mask - 1;
                }
                let mut mask = m;
                while mask != 0 {
                    let j = mask.trailing_zeros() as usize;
                    if widths[j] < max {
                        widths[j] = max;
                        changed = true
                    }
                    mask &= mask - 1;
                }
            }
            if !changed {
                break;
            }
        }
        Some(Self {
            x,
            y,
            bound,
            active,
            widths,
        })
    }

    fn bits(&self) -> usize {
        usize::BITS as usize - self.bound.leading_zeros() as usize
    }

    fn project(&self, ts: &Transys, l: &Layout) -> (Transys, Vec<Lit>) {
        let mut w = ts.clone();
        let mut subst = VarLMap::new();
        let mut high = vec![];
        let bits = self.bits();
        for (i, (&width, word)) in self
            .widths
            .iter()
            .zip(l.words.chunks_exact(WIDTH))
            .enumerate()
        {
            // Represent (x,y) by (x-y,0). Leave a carry bit in the
            // search, so crossing the proposed range can be blocked.
            let keep = if i == self.y {
                0
            } else if i == self.x {
                bits + 1
            } else {
                width
            };
            for &v in &word[..WIDTH - keep] {
                subst.insert(v.var(), Lit::FALSE);
                let next = ts.next(v);
                subst.insert(next.var(), Lit::constant(!next.polarity()));
                if i != self.x && i != self.y {
                    high.push(v)
                }
            }
        }
        let word = l.word(self.x);
        let upper = word[WIDTH - bits - 1];
        let excess = if self.bound + 2 == 1 << bits {
            let max = w.rel.new_and(word[WIDTH - bits..].iter().copied());
            w.rel.new_or([upper, max])
        } else {
            upper
        };
        let entered = w.rel.new_or(l.pc.clone());
        let overflow = w.rel.new_and([l.valid, excess, entered]);
        w.bad[0] = w.rel.new_or([w.bad[0], overflow]);
        let mut restore = Restore::new(&w);
        w.replace(&subst, &mut restore);
        // Guide the auxiliary search toward paths that stay valid. The
        // last state need not have a valid continuation. This restriction
        // never enters the full-width induction check.
        let next_valid = w.next(l.valid);
        let keep = w.rel.new_or([next_valid, w.bad[0]]);
        w.constraint.push(keep);
        (w, high)
    }
}

// Two's complement difference, least significant bit first.
fn subtract(ts: &mut Transys, x: &[Lit], y: &[Lit]) -> Vec<Lit> {
    let mut carry = Lit::TRUE;
    let mut result = vec![];
    for (&a, &b) in x.iter().zip(y).rev() {
        let t = ts.rel.new_xor(a, !b);
        let p = ts.rel.new_and([a, !b]);
        let q = ts.rel.new_and([t, carry]);
        result.push(ts.rel.new_xor(t, carry));
        carry = ts.rel.new_or([p, q]);
    }
    result
}

// The auxiliary model may omit concrete transitions. Reconstruct the
// entire difference and every discarded high bit before testing induction.
// Conditions on the control code are part of the candidate predicate.
fn lift(
    ts: &Transys,
    l: &Layout,
    p: &Projection,
    high: Vec<Lit>,
    cubes: Vec<logicrs::LitVec>,
) -> Option<Transys> {
    let mut proof = ts.clone();
    let dx = subtract(&mut proof, l.word(p.x), l.word(p.y));
    let mut map: Vec<_> = (0..ts.rel.num_var()).map(|i| Var::new(i).lit()).collect();
    for (&v, &bit) in l.word(p.x).iter().rev().zip(&dx) {
        map[usize::from(v.var())] = bit;
    }
    for &v in l.word(p.y) {
        map[usize::from(v.var())] = Lit::FALSE;
    }
    let mut errors = vec![];
    for cube in cubes {
        let mut terms = vec![];
        for &x in cube.iter() {
            if !x.var().is_constant() && !ts.latch.contains(&x.var()) {
                return None;
            }
            terms.push(map[usize::from(x.var())].not_if(!x.polarity()));
        }
        errors.push(proof.rel.new_and(terms));
    }
    let inv_err = proof.rel.new_or(errors);
    let hi_err = proof.rel.new_or(high);
    let diff_err = proof.rel.new_or(dx.into_iter().skip(p.bits()));
    let acts: Vec<_> = p
        .active
        .iter()
        .map(|&k| proof.rel.new_and(mode(&l.pc, k)))
        .collect();
    let active = proof.rel.new_or(acts);
    let err = proof.rel.new_or([hi_err, inv_err, diff_err]);
    let wrong = proof.rel.new_and([active, l.valid, err]);
    let early = proof.rel.new_and([l.valid, !l.reset]);
    proof.bad[0] = proof.rel.new_or([ts.bad[0], wrong, early]);
    Some(proof)
}

fn verify(proof: Transys, pc: &[Lit], stop: &impl Fn() -> bool) -> Option<BlProof> {
    let bad = proof.bad[0];
    let mut base = CaDiCaL::new();
    proof.load_init(&mut base);
    proof.load_trans(&mut base, true);
    if stop() || base.solve_limited(&[bad], 10000)? {
        return None;
    }
    drop(base);
    let mut u = TransysUnroll::new(&proof);
    u.unroll();
    let mut sat = CaDiCaL::new();
    sat.new_var_to(u.max_var);
    sat.add_clause(&[!bad]);
    sat.add_clause(&[u.lit_next(bad, 1)]);
    u.load_trans(&mut sat, 0, true);
    // Only the candidate error is queried in the second frame. Dropping
    // unrelated clauses weakens the query, so UNSAT still proves the step.
    let cone = proof.rel.fanins([bad.var()]);
    for (v, clauses) in proof.rel.iter() {
        if cone.contains(&v) {
            for c in clauses {
                let next: Vec<_> = c.iter().map(|&l| u.lit_next(l, 1)).collect();
                sat.add_clause(&next);
            }
        }
    }
    // Reuse learned clauses but split on *all* current control codes.
    // The projection's active list is only a heuristic for building I.
    for code in 0..1 << pc.len() {
        if stop() || sat.solve_limited(&mode(pc, code), 40000)? {
            return None;
        }
    }
    Some(BlProof::new(proof))
}

// The auxiliary search uses the original circuit. Try it after the
// cheap trace probes, before simplifying a second copy for ordinary IC3.
pub(super) fn prove(
    ts: &Transys,
    options: &IC3Config,
    base: &EngineBase,
    started: std::time::Instant,
) -> Option<BlProof> {
    let stop = || base.ctrl.is_terminated() || options.time_limit_hit(started);
    if stop() {
        return None;
    }
    let layout = Layout::detect(ts)?;
    let p = Projection::discover(ts, &layout, &stop)?;
    log::debug!(
        "trying word difference {} - {} with bound {} at {} control locations",
        p.x,
        p.y,
        p.bound,
        p.active.len()
    );
    let (model, high) = p.project(ts, &layout);
    let mut cfg = IC3Config::default();
    cfg.adaptive = false;
    cfg.ctg = false;
    cfg.preproc.scorr = false;
    cfg.preproc.frts = false;
    cfg.rseed = options.rseed;
    cfg.time_limit = Some(options.time_limit.map_or(42, |t| {
        t.saturating_sub(started.elapsed().as_secs()).min(42)
    }));
    let mut inner = IC3::new(cfg, model, VarSymbols::default());
    inner.set_ctrl(base.ctrl.clone());
    if stop() || !matches!(inner.check()[0], McResult::UNSAT) {
        return None;
    }
    let cubes = inner.invariant();
    log::debug!("checking {} offset clauses", cubes.len());
    let proof = lift(ts, &layout, &p, high, cubes)?;
    verify(proof, &layout.pc, &stop)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn difference_keeps_the_borrow_across_all_bits() {
        let mut ts = Transys::new();
        let mut input = || {
            let v = ts.new_var();
            ts.add_input(v);
            v.lit()
        };
        let x: [Lit; 4] = std::array::from_fn(|_| input());
        let y: [Lit; 4] = std::array::from_fn(|_| input());
        let diff = subtract(&mut ts, &x, &y);
        let mut sat = CaDiCaL::new();
        ts.load_trans(&mut sat, false);
        for a in 0..16usize {
            for b in 0..16usize {
                let mut hyp = mode(&x, a.reverse_bits() >> (usize::BITS - 4));
                hyp.extend(mode(&y, b.reverse_bits() >> (usize::BITS - 4)));
                assert!(sat.solve(&hyp));
                for l in mode(&diff, a.wrapping_sub(b)) {
                    hyp.push(!l);
                    assert!(!sat.solve(&hyp));
                    hyp.pop();
                }
            }
        }
    }

    #[test]
    fn sample_comparison_and_reject_an_unseen_high_bit() {
        let mut ts = Transys::new();
        let mut reg = |init| {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::constant(init)), v.lit());
            v.lit()
        };
        let valid = reg(true);
        let reset = reg(true);
        let pc = vec![reg(true), reg(false)];
        let words = (0..64).map(|i| reg(i == 29 || i == 30)).collect();
        let layout = Layout {
            valid,
            reset,
            pc,
            words,
        };
        let d = subtract(&mut ts, layout.word(0), layout.word(1));
        let cmp = ts.rel.new_and(mode(&d, 6));
        assert!(!cmp.var().is_constant());
        ts.bad.push(Lit::FALSE);
        let masks = layout.support(&ts);
        assert_eq!(layout.comparison(&ts, &masks), Some((0, 1, 6)));
        let p = Projection {
            x: 0,
            y: 1,
            bound: 6,
            active: vec![1],
            widths: vec![3, 3],
        };
        let test = |ts: &Transys| {
            let proof = lift(ts, &layout, &p, vec![], vec![]).unwrap();
            verify(proof, &layout.pc, &|| false).is_some()
        };
        assert!(test(&ts));
        let high = layout.word(0)[0].var();
        ts.next.insert(high, Lit::TRUE);
        assert!(!test(&ts));
        ts.init.insert(high, Lit::TRUE);
        assert!(!test(&ts));
    }

    #[test]
    fn projected_error_does_not_need_a_successor() {
        let mut ts = Transys::new();
        let valid = ts.new_var();
        ts.add_latch(valid, Some(Lit::TRUE), Lit::FALSE);
        let reset = ts.new_var();
        ts.add_latch(reset, Some(Lit::TRUE), Lit::TRUE);
        let mut state = || {
            let i = ts.new_var();
            ts.add_input(i);
            let v = ts.new_var();
            ts.add_latch(v, None, i.lit());
            v.lit()
        };
        let layout = Layout {
            valid: valid.lit(),
            reset: reset.lit(),
            pc: vec![state(), state()],
            words: (0..64).map(|_| state()).collect(),
        };
        ts.bad.push(layout.pc[0]);
        let p = Projection {
            x: 0,
            y: 1,
            bound: 6,
            active: vec![1],
            widths: vec![3, 3],
        };
        let (aux, _) = p.project(&ts, &layout);
        let mut sat = CaDiCaL::new();
        aux.load_trans(&mut sat, true);
        assert!(sat.solve(&[layout.pc[0], aux.bad[0]]));
        assert!(!sat.solve(&[!aux.bad[0]]));
        assert!(ts.constraint.is_empty());
    }

    #[test]
    fn induction_checks_the_last_control_code() {
        let mut ts = Transys::new();
        let pc = (0..3)
            .map(|_| {
                let v = ts.new_var();
                ts.add_latch(v, Some(Lit::TRUE), v.lit());
                v.lit()
            })
            .collect::<Vec<_>>();
        let flag = ts.new_var();
        let last = ts.rel.new_and(pc.iter().copied());
        ts.add_latch(flag, Some(Lit::FALSE), last);
        let bad = ts.rel.new_and([flag.lit(), pc[0]]);
        ts.bad.push(bad);
        assert!(verify(ts, &pc, &|| false).is_none());
    }
}
