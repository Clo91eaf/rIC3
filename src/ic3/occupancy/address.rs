//! Learn an address difference from the number of pending slots.
//! A projected search proposes clauses. All original bits, including
//! the high bits omitted during the search, must pass induction.
use super::*;
mod ranked;
use ranked::Ranked;

enum Observation {
    Compare(Var),
    Ranked(Ranked),
}

struct Prediction {
    front: Vec<Lit>,
    any: Lit,
    data: Vec<(Var, Lit)>,
    error: Lit,
    mismatches: Vec<LitVec>,
}

// A property monitoring two address streams compares two
// words and a carry. Its other fanin selects a valid observation and
// refers to a family of three-literal pending-slot tests.
struct Layout {
    observation: Observation,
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
                            observation: Observation::Compare(gate),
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
        ts.latch().filter(|v| bad.contains(v)).find_map(|v| {
            let root = ts.next(v.lit()).var();
            Self::ranked(ts, root)
        })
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

    // For a nonempty set, advance to the next aligned block then
    // add one block per additional pending entry.
    fn advance(w: &mut Transys, base: &[Lit], pending: &[Lit]) -> (Vec<Lit>, Lit) {
        let any = w.rel.new_or(pending.iter().copied());
        let mut sum = base.to_vec();
        for x in &mut sum[..2] {
            *x = w.rel.new_and([*x, !any]);
        }
        for mut add in pending.iter().copied() {
            for bit in &mut sum[2..] {
                let val = w.rel.new_xor(*bit, add);
                add = w.rel.new_and([*bit, add]);
                *bit = val;
            }
        }
        (sum, any)
    }

    fn prediction(&self, w: &mut Transys, view: View) -> Prediction {
        let projected = matches!(view, View::Projected);
        let n = if matches!(view, View::Original) {
            self.front.len()
        } else {
            self.width()
        };
        let read = |w: &Transys, x: Lit| {
            if matches!(view, View::Successor) {
                w.next(x)
            } else {
                x
            }
        };
        let mut pending = vec![];
        for slot in &self.slots {
            let terms = slot.map(|x| read(w, x));
            pending.push(w.rel.new_and(terms));
        }
        let mut carry = read(w, self.carry.lit());
        let mut base = vec![];
        for (i, v) in self.back.iter().take(n).enumerate() {
            let b = if projected && i >= 2 {
                Lit::FALSE
            } else {
                read(w, v.lit())
            };
            base.push(w.rel.new_xor(b, carry));
            carry = w.rel.new_and([b, carry]);
        }
        let mut errors = vec![];
        let mut data = vec![];
        let valid = read(w, self.valid.lit());
        let mut mismatches = vec![];
        if let Observation::Ranked(r) = &self.observation {
            // A live slot stores the address shifted right by one.
            // Its distance from the back counts only older live slots.
            for (i, row) in r.before.iter().enumerate() {
                let mut older = vec![];
                for (&v, &active) in row.iter().zip(&pending) {
                    let prior = read(w, v.lit());
                    older.push(w.rel.new_and([active, prior]));
                }
                let (word, _) = Self::advance(w, &base, &older);
                let mut diffs = vec![];
                for (j, &v) in r.data[i].iter().enumerate() {
                    if projected && j > 0 {
                        data.push((v, word.get(j + 1).copied().unwrap_or(Lit::FALSE)));
                    } else if j + 1 < n {
                        let bit = read(w, v.lit());
                        diffs.push(w.rel.new_xor(word[j + 1], bit));
                    }
                }
                // Check low bits first so the SAT solver can reuse facts
                // about carries when it moves up the same word.
                if matches!(view, View::Original) {
                    mismatches.extend(diffs.iter().map(|&d| LitVec::from([pending[i], d, valid])));
                }
                let mismatch = w.rel.new_or(diffs);
                errors.push(w.rel.new_and([pending[i], mismatch]));
            }
        }
        let (front, any) = Self::advance(w, &base, &pending);
        let mut diffs = vec![];
        for (&v, &x) in self
            .front
            .iter()
            .zip(&front)
            .take(if projected { 2 } else { n })
        {
            let bit = read(w, v.lit());
            diffs.push(w.rel.new_xor(x, bit));
        }
        if matches!(view, View::Original) {
            mismatches.extend(diffs.iter().map(|&d| LitVec::from([d, valid])));
        }
        errors.push(w.rel.new_or(diffs));
        let different = w.rel.new_or(errors);
        let error = w.rel.new_and([valid, different]);
        Prediction {
            front,
            any,
            data,
            error,
            mismatches,
        }
    }
    // The alignment bits also feed control logic while the monitor
    // is inactive. Keep both pairs of low bits as independent state.
    // Use free inputs for copies of high front bits into other registers.
    fn project(&self, ts: &Transys) -> Option<(Transys, Var)> {
        let mut w = ts.clone();
        let pred = self.prediction(&mut w, View::Projected);
        let mut map: Vec<_> = (0..ts.rel.num_var()).map(|i| Var::new(i).lit()).collect();
        for &v in &self.back[2..] {
            map[usize::from(v)] = Lit::FALSE;
        }
        for (i, &v) in self.front.iter().enumerate().skip(2) {
            map[usize::from(v)] = if let Some(&bit) = pred.front.get(i) {
                bit
            } else {
                let input = w.new_var();
                w.add_input(input);
                input.lit()
            };
        }
        if let Observation::Compare(v) = self.observation {
            map[usize::from(v)] = !pred.any;
        }
        for &(v, bit) in &pred.data {
            map[usize::from(v)] = bit;
        }
        rebuild(ts, &mut w, &mut map)?;
        for l in w.next.values_mut().chain(w.constraint.iter_mut()) {
            *l = map[usize::from(l.var())].not_if(!l.polarity());
        }
        // Report a disagreement on the next state through a latch so
        // the environment constraints there are checked as well.
        let diff = self.prediction(&mut w, View::Successor).error;
        let err = w.new_var();
        w.add_latch(err, Some(Lit::FALSE), diff);
        let original = ts.bad[0];
        let bad = map[usize::from(original.var())].not_if(!original.polarity());
        w.bad[0] = w.rel.new_or([err.lit(), bad, pred.error]);
        for &v in self.back[2..].iter().chain(&self.front[2..]) {
            w.next.insert(v, Lit::FALSE);
        }
        for (v, _) in pred.data {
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
        let pred = self.prediction(&mut proof, View::Original);
        let mut errors = vec![pred.error, ts.bad[0]];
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
        check_invariant(proof, bad, &pred.mismatches, stop)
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
                observation: Observation::Compare(comparison),
            },
        )
    }

    #[test]
    fn address_alignment_carry_and_wraparound() {
        let (mut ts, layout) = circuit();
        let pred = layout.prediction(&mut ts, View::Original).front;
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
    fn shifted_slot_addresses_depend_on_order_and_activity() {
        let (mut ts, mut layout) = circuit();
        let mut reg = || {
            let v = ts.new_var();
            ts.add_latch(v, None, v.lit());
            v
        };
        let data: Vec<Vec<_>> = (0..2).map(|_| (0..11).map(|_| reg()).collect()).collect();
        let before: Vec<Vec<_>> = (0..2).map(|_| (0..2).map(|_| reg()).collect()).collect();
        let slot_high = data[1][10];
        layout.observation = Observation::Ranked(Ranked { data, before });
        let Observation::Ranked(r) = &layout.observation else {
            unreachable!()
        };
        let error = layout.prediction(&mut ts, View::Original).error;
        let mut sat = cadical::CaDiCaL::new();
        ts.load_trans(&mut sat, false);
        // With z=7 the first two addresses are 7 and 8. The slot
        // stores bits 1 and above, while front advances to 12.
        for mask in 0usize..4 {
            for first in 0..2 {
                let mut input = vec![layout.valid.lit(), layout.carry.lit()];
                for (i, slot) in layout.slots.iter().enumerate() {
                    input.extend([slot[0].not_if(mask & (1 << i) == 0), slot[1], slot[2]]);
                    for (j, v) in r.before[i].iter().enumerate() {
                        input.push(v.lit().not_if(j != first || i == j));
                    }
                }
                let mut assign = |word: &[Var], n: usize| {
                    input.extend(
                        word.iter()
                            .enumerate()
                            .map(|(i, v)| v.lit().not_if(n & (1 << i) == 0)),
                    );
                };
                assign(&layout.back, 6);
                assign(&layout.front, [7, 8, 8, 12][mask]);
                assign(&r.data[first], 3);
                assign(&r.data[1 - first], if mask == 3 { 4 } else { 3 });
                input.push(!error);
                assert!(sat.solve(&input));
                let high = input.iter_mut().find(|x| x.var() == slot_high).unwrap();
                *high = !*high;
                assert_eq!(sat.solve(&input), mask & 2 == 0);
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
    fn matching_addresses_do_not_excuse_a_broken_state_clause() {
        let (mut ts, layout) = circuit();
        let flag = ts.new_var();
        ts.add_latch(flag, Some(Lit::FALSE), Lit::TRUE);
        let (_, err) = layout.project(&ts).unwrap();
        // All address bits stay correct, but the proposed clause !flag
        // is only true initially. The unrestricted step must catch it.
        assert!(layout.lift(&ts, err, vec![], &|| false).is_some());
        let cubes = vec![LitVec::from(flag.lit())];
        assert!(layout.lift(&ts, err, cubes, &|| false).is_none());
    }

    #[test]
    fn an_inactive_slot_can_store_any_address() {
        let (mut ts, mut layout) = circuit();
        let mut reg = || {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            v
        };
        let data: Vec<Vec<_>> = (0..2).map(|_| (0..11).map(|_| reg()).collect()).collect();
        let before = (0..2).map(|_| (0..2).map(|_| reg()).collect()).collect();
        ts.next.insert(data[0][10], Lit::TRUE);
        layout.observation = Observation::Ranked(Ranked { data, before });
        let (_, err) = layout.project(&ts).unwrap();
        // Ensure the first slot stays inactive for every predecessor,
        // including states other than reset.
        let active = layout.slots[0][0];
        ts.constraint.push(!active);
        assert!(layout.lift(&ts, err, vec![], &|| false).is_some());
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
