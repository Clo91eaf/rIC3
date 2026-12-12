//! Learn an address difference from the number of pending slots.
//! A projected search proposes clauses. All original bits, including
//! the high bits omitted during the search, must pass induction.
use super::*;

// A property monitoring two address streams compares two
// words and a carry. Its other fanin selects a valid observation and
// refers to a family of three-literal pending-slot tests.
struct Layout {
    comparison: Var,
    front: Vec<Var>,
    back: Vec<Var>,
    carry: Var,
    valid: Var,
    slots: Vec<[Lit; 3]>,
}

impl Layout {
    fn detect(ts: &Transys) -> Option<Self> {
        if ts.rel.num_var() > 12000 || ts.bad.len() != 1 || ts.constraint.is_empty() {
            return None;
        }
        let bad = ts.rel.fanins([ts.bad[0].var()]);
        for v in ts.latch().filter(|x| bad.contains(x)) {
            let root = ts.next(v.lit()).var();
            let deps = ts.rel.dep(root);
            if !(2..=8).contains(&deps.len()) {
                continue;
            }
            for &gate in deps {
                let Some((front, back, carry)) = Self::words(ts, gate) else {
                    continue;
                };
                for &other in deps {
                    if gate == other || ts.rel.is_leaf(other) {
                        continue;
                    }
                    let mut flags = ts
                        .rel
                        .dep(other)
                        .iter()
                        .copied()
                        .filter(|&x| ts.is_latch(x));
                    let Some(valid) = flags.next() else { continue };
                    if flags.next().is_some() || ts.init(valid) != Some(Lit::FALSE) {
                        continue;
                    }
                    let cone = ts.rel.fanins([other]);
                    if ts.input().any(|x| cone.contains(&x)) {
                        continue;
                    }
                    let mut slots = vec![];
                    for &x in cone.iter() {
                        let mut terms = vec![];
                        if Self::terms(ts, x.lit(), &mut terms, 0) && terms.len() == 3 {
                            slots.push([terms[0], terms[1], terms[2]]);
                        }
                    }
                    if (2..=8).contains(&slots.len()) {
                        slots.sort_unstable();
                        return Some(Self {
                            comparison: gate,
                            front,
                            back,
                            carry,
                            valid,
                            slots,
                        });
                    }
                }
            }
        }
        None
    }

    // Consecutive runs of latch indices suggest word boundaries. Choose
    // the word whose low bit is compared last as the front pointer.
    fn words(ts: &Transys, gate: Var) -> Option<(Vec<Var>, Vec<Var>, Var)> {
        let cone = ts.rel.fanins([gate]);
        if ts.input().any(|x| cone.contains(&x)) {
            return None;
        }
        let mut runs = Vec::new();
        for r in ts
            .latch
            .chunk_by(|a, b| cone.contains(a) == cone.contains(b))
        {
            if cone.contains(&r[0]) {
                runs.push(r);
            }
        }
        if runs.len() != 3 {
            return None;
        }
        runs.sort_by_key(|r| r.len());
        let width = runs[1].len();
        if runs[0].len() != 1 || !(12..=64).contains(&width) || width != runs[2].len() {
            return None;
        }
        let direct = ts.rel.dep(gate);
        if direct.contains(runs[1].last()?) {
            runs.swap(1, 2);
        }
        if !direct.contains(runs[2].last()?) || direct.contains(runs[1].last()?) {
            return None;
        }
        let bits = |w: &[Var]| w.iter().rev().copied().collect::<Vec<_>>();
        Some((bits(runs[2]), bits(runs[1]), runs[0][0]))
    }

    // Read a small conjunction directly from its defining clauses.
    fn terms(ts: &Transys, x: Lit, out: &mut Vec<Lit>, depth: usize) -> bool {
        if out.len() >= 3 || depth > 2 {
            return false;
        }
        let v = x.var();
        if ts.is_latch(v) {
            out.push(x);
            return true;
        }
        let cs = &ts.rel[v];
        if !(3..=4).contains(&cs.len()) {
            return false;
        }
        let Some(c) = cs
            .iter()
            .find(|c| c.last() == x && c.as_slice().len() == cs.len())
        else {
            return false;
        };
        c.as_slice()[..cs.len() - 1]
            .iter()
            .all(|&l| Self::terms(ts, !l, out, depth + 1))
    }
}

enum View {
    Projected,
    Successor,
    Original,
}

impl Layout {
    fn width(&self) -> usize {
        // Two alignment bits and one extra bit beyond the largest count.
        3 + (usize::BITS - self.slots.len().leading_zeros()) as usize
    }

    // Let z = back + carry. With an empty queue, front = z.
    // Otherwise advance the aligned address by one block per pending
    // entry. The block size here is four address units.
    fn prediction(&self, w: &mut Transys, view: View) -> (Vec<Lit>, Lit, Lit) {
        let n = if !matches!(view, View::Original) {
            self.width()
        } else {
            self.front.len()
        };
        let read = |x: Lit| {
            if matches!(view, View::Successor) {
                w.next(x)
            } else {
                x
            }
        };
        let current = |v: &Var| read(v.lit());
        let valid = current(&self.valid);
        let mut carry = current(&self.carry);
        let slots: Vec<_> = self.slots.iter().map(|s| s.map(read)).collect();
        let back: Vec<_> = self.back.iter().take(n).map(current).collect();
        let front: Vec<_> = self.front.iter().take(n).map(current).collect();
        let pending: Vec<_> = slots.into_iter().map(|s| w.rel.new_and(s)).collect();
        let any = w.rel.new_or(pending.iter().copied());
        let mut sum = vec![];
        for (i, &bit) in back.iter().enumerate() {
            let b = if matches!(view, View::Projected) && i >= 2 {
                Lit::FALSE
            } else {
                bit
            };
            let mut val = w.rel.new_xor(b, carry);
            carry = w.rel.new_and([b, carry]);
            if i < 2 {
                val = w.rel.new_and([val, !any]);
            }
            sum.push(val);
        }
        for mut add in pending {
            for bit in &mut sum[2..] {
                let val = w.rel.new_xor(*bit, add);
                add = w.rel.new_and([*bit, add]);
                *bit = val;
            }
        }
        let diffs: Vec<_> = sum
            .iter()
            .zip(front)
            .map(|(&x, y)| w.rel.new_xor(x, y))
            .collect();
        let different = w.rel.new_or(diffs);
        let error = w.rel.new_and([valid, different]);
        (sum, any, error)
    }

    // The alignment bits also feed control logic while the monitor
    // is inactive. Keep both pairs of low bits as independent state.
    // Use free inputs for copies of high front bits into other registers.
    fn project(&self, ts: &Transys) -> Option<(Transys, Var)> {
        let mut w = ts.clone();
        let (pred, any, _) = self.prediction(&mut w, View::Projected);
        let mut map: Vec<_> = (0..ts.rel.num_var()).map(|i| Var::new(i).lit()).collect();
        for &v in &self.back[2..] {
            map[usize::from(v)] = Lit::FALSE;
        }
        for (i, &v) in self.front.iter().enumerate().skip(2) {
            map[usize::from(v)] = if let Some(&bit) = pred.get(i) {
                bit
            } else {
                let input = w.new_var();
                w.add_input(input);
                input.lit()
            };
        }
        map[usize::from(self.comparison)] = !any;
        rebuild(ts, &mut w, &mut map)?;
        for l in w.next.values_mut().chain(w.constraint.iter_mut()) {
            *l = map[usize::from(l.var())].not_if(!l.polarity());
        }
        // Report a disagreement on the next state through a latch so
        // the environment constraints there are checked as well.
        let (_, _, diff) = self.prediction(&mut w, View::Successor);
        let err = w.new_var();
        w.add_latch(err, Some(Lit::FALSE), diff);
        let low: Vec<_> = (0..2)
            .map(|i| w.rel.new_xor(self.front[i].lit(), pred[i]))
            .collect();
        let mismatch = w.rel.new_or(low);
        let extra = w.rel.new_and([self.valid.lit(), mismatch]);
        let original = ts.bad[0];
        let bad = map[usize::from(original.var())].not_if(!original.polarity());
        w.bad[0] = w.rel.new_or([err.lit(), bad, extra]);
        for &v in self.back[2..].iter().chain(&self.front[2..]) {
            w.next.insert(v, Lit::FALSE);
        }
        Some((w, err))
    }

    fn lift(
        &self,
        ts: &Transys,
        err: Var,
        cubes: Vec<LitVec>,
        stop: &impl Fn() -> bool,
    ) -> Option<BlProof> {
        let mut proof = ts.clone();
        let (_, _, diff) = self.prediction(&mut proof, View::Original);
        let mut errors = vec![diff, ts.bad[0]];
        for c in cubes {
            let mut terms = vec![];
            for &x in c.iter() {
                if x.var() == err {
                    terms.push(Lit::constant(!x.polarity()));
                } else if x.var().is_constant() || ts.is_latch(x.var()) {
                    terms.push(x);
                } else {
                    return None;
                }
            }
            errors.push(proof.rel.new_and(terms));
        }
        let bad = proof.rel.new_or(errors);
        check_invariant(proof, bad, stop)
    }
}

pub(super) fn prove(engine: &IC3) -> Option<BlProof> {
    let ts = &engine.ots;
    let layout = Layout::detect(ts)?;
    let (aux, err) = layout.project(ts)?;
    if engine.is_interrupted() {
        return None;
    }
    let mut cfg = IC3Config::default();
    cfg.adaptive = false;
    cfg.rseed = engine.cfg.rseed;
    cfg.time_limit = Some(engine.cfg.time_limit.map_or(28, |t| {
        t.saturating_sub(engine.statistic.time.time().as_secs())
            .min(28)
    }));
    let mut inner = IC3::new(cfg, aux, VarSymbols::default());
    inner.set_ctrl(engine.ctrl.clone());
    if !matches!(inner.check()[0], McResult::UNSAT) {
        return None;
    }
    let mut cubes = inner.invariant();
    cubes.extend(inner.rst.eq_invariant());
    log::debug!(
        "checking {} projected clauses against {}-bit addresses with {} slots",
        cubes.len(),
        layout.front.len(),
        layout.slots.len()
    );
    layout.lift(ts, err, cubes, &|| engine.is_interrupted())
}

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::satif::Satif;

    fn circuit() -> (Transys, Layout) {
        let mut ts = Transys::new();
        let mut reg = || {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            v
        };
        let front = (0..12).map(|_| reg()).collect();
        let back = (0..12).map(|_| reg()).collect();
        let carry = reg();
        let valid = reg();
        let slots = (0..2)
            .map(|_| [reg().lit(), !reg().lit(), !reg().lit()])
            .collect();
        let comparison = ts.new_var();
        ts.add_input(comparison);
        ts.init.insert(valid, Lit::TRUE);
        ts.bad.push(Lit::FALSE);
        (
            ts,
            Layout {
                front,
                back,
                carry,
                valid,
                slots,
                comparison,
            },
        )
    }

    #[test]
    fn address_alignment_carry_and_wraparound() {
        let (mut ts, layout) = circuit();
        let (pred, _, _) = layout.prediction(&mut ts, View::Original);
        let mut sat = cadical::CaDiCaL::new();
        ts.load_trans(&mut sat, false);
        for n in [0usize, 1, 2, 3, 4, 5, 4089, 4092, 4094, 4095] {
            for c in [0usize, 1] {
                for mask in 0usize..4 {
                    let mut input = vec![layout.carry.lit().not_if(c == 0)];
                    for (i, slot) in layout.slots.iter().enumerate() {
                        input.extend([slot[0].not_if(mask & (1 << i) == 0), slot[1], slot[2]]);
                    }
                    for (i, v) in layout.back.iter().enumerate() {
                        input.push(v.lit().not_if((n >> i) & 1 == 0));
                    }
                    let z = n + c;
                    let expected = if mask == 0 {
                        z
                    } else {
                        (z & !3) + 4 * mask.count_ones() as usize
                    };
                    assert!(sat.solve(&input));
                    for (i, &x) in pred.iter().enumerate() {
                        input.push(x.not_if((expected >> i) & 1 != 0));
                        assert!(!sat.solve(&input));
                        input.pop();
                    }
                }
            }
        }
    }

    #[test]
    fn lift_rejects_initial_step_and_property_violations() {
        let (mut ts, layout) = circuit();
        let (_, err) = layout.project(&ts).unwrap();
        let prove = |t: &Transys| layout.lift(t, err, vec![], &|| false).is_some();
        assert!(prove(&ts));
        let high = layout.front[11];
        ts.init.insert(high, Lit::TRUE);
        assert!(!prove(&ts));
        ts.init.insert(high, Lit::FALSE);
        ts.next.insert(high, Lit::TRUE);
        assert!(!prove(&ts));
        ts.next.insert(high, high.lit());
        ts.bad[0] = layout.valid.lit();
        assert!(!prove(&ts));
    }

    #[test]
    fn recognize_words_in_either_order_and_reject_a_missing_carry() {
        for reverse in [false, true] {
            let mut ts = Transys::new();
            let mut reg = || {
                let v = ts.new_var();
                ts.add_latch(v, None, v.lit());
                v
            };
            let first: Vec<_> = (0..16).map(|_| reg()).collect();
            reg();
            let carry = reg();
            reg();
            let second: Vec<_> = (0..16).map(|_| reg()).collect();
            let (front, back) = if reverse {
                (second, first)
            } else {
                (first, second)
            };
            let group = ts
                .rel
                .new_and(front[..15].iter().chain(&back).map(|v| v.lit()));
            let partial = ts.rel.new_and([group, front[15].lit()]);
            assert!(Layout::words(&ts, partial.var()).is_none());
            let comparison = ts.rel.new_and([group, front[15].lit(), carry.lit()]);
            let (f, b, c) = Layout::words(&ts, comparison.var()).unwrap();
            assert_eq!(f, front.into_iter().rev().collect::<Vec<_>>());
            assert_eq!(b, back.into_iter().rev().collect::<Vec<_>>());
            assert_eq!(c, carry);
        }
    }
}
