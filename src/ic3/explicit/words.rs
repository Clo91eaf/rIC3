//! Abstract reachability with a concrete control location and a partition
//! of data words. Keep small values separate until a larger value is seen.
//! The partition retains equalities even when absolute values are unknown.
//! Check closure on the original transition relation by reusing the
//! exclusions from exploration. Check the base and safety independently.
use super::IC3;
use crate::{
    BlProof,
    ic3::sim::{evaluate, read},
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use giputils::hash::GHashMap;
use logicrs::{Lit, satif::Satif};
use std::collections::VecDeque;

const WIDTH: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Value {
    Constant(u32),
    // The least word index in this class, including singleton classes.
    Class(usize),
}

type Key = (usize, Vec<Option<u32>>);

// Every test in the final region must follow from the blocked region.
// Two words with the same old value share either a constant or a
// representative. A singleton imposes no condition.
fn covered(old: &[Value], region: &[Value]) -> bool {
    old.len() == region.len()
        && region.iter().enumerate().all(|(i, &v)| match v {
            Value::Class(j) => old.get(j) == Some(&old[i]),
            Value::Constant(_) => old[i] == v,
        })
}

// Split equalities broken by the sample and weaken constants to equality
// classes. Two different old classes may never be reunited by one sample.
fn join(old: &mut [Value], sample: &[u32]) -> bool {
    let mut repr = GHashMap::default();
    let mut changed = false;
    for (i, (v, &x)) in old.iter_mut().zip(sample).enumerate() {
        if *v == Value::Constant(x) {
            continue;
        }
        let new = Value::Class(*repr.entry((*v, x)).or_insert(i));
        changed |= *v != new;
        *v = new;
    }
    changed
}

fn pack(bits: &[Lit], mut value: impl FnMut(Lit) -> Option<bool>) -> Option<u32> {
    let mut word = 0;
    for &l in bits {
        word = (word << 1) | u32::from(value(l)?);
    }
    Some(word)
}

fn location(bits: &[Lit], mut value: impl FnMut(Lit) -> Option<bool>) -> Option<usize> {
    let mut index = None;
    for (i, &l) in bits.iter().enumerate() {
        if value(l)? && index.replace(i).is_some() {
            return None;
        }
    }
    index
}

fn control(bits: &[Lit], index: usize) -> impl Iterator<Item = Lit> + '_ {
    bits.iter()
        .enumerate()
        .map(move |(i, &l)| l.not_if(i != index))
}

// Each returned literal tests a single bit of the corresponding word.
fn conditions(data: &[Lit], i: usize, v: Value, mut eq: impl FnMut(Lit, Lit) -> Lit) -> Vec<Lit> {
    let lhs = &data[i * WIDTH..(i + 1) * WIDTH];
    match v {
        Value::Constant(x) => lhs
            .iter()
            .rev()
            .enumerate()
            .map(|(j, &l)| l.not_if((x >> j) & 1 == 0))
            .collect(),
        Value::Class(j) if j == i => Vec::new(),
        Value::Class(j) => lhs
            .iter()
            .zip(&data[j * WIDTH..])
            .filter_map(|(&a, &b)| (a != b).then(|| eq(a, b)))
            .collect(),
    }
}

#[derive(Default)]
struct Equalities(GHashMap<(Lit, Lit), Lit>);
impl Equalities {
    fn encode(&mut self, sat: &mut CaDiCaL, data: &[Lit], values: &[Value]) -> Vec<Lit> {
        let mut out = vec![];
        for (i, &v) in values.iter().enumerate() {
            out.extend(conditions(data, i, v, |a, b| {
                *self.0.entry((a, b)).or_insert_with(|| {
                    let q = sat.new_var().lit();
                    for c in [[!q, !a, b], [!q, a, !b], [q, a, b], [q, !a, !b]] {
                        sat.add_clause(&c);
                    }
                    q
                })
            }));
        }
        out
    }
}

// The property and constraints have no data or input support. Classify
// all single-bit control positions together, solely to guide exploration.
fn classify(ts: &Transys, pc: &[Lit]) -> (u64, u64) {
    let mut bits = vec![0u64; ts.rel.num_var()];
    for (i, &v) in pc.iter().enumerate() {
        bits[usize::from(v.var())] = 1 << i;
    }
    let mut gates = vec![];
    for (v, clauses) in ts.rel.iter().skip(1) {
        for c in clauses {
            if let Some((&out, deps)) = c.as_slice().split_last()
                && out.polarity()
            {
                gates.push((v, deps));
            }
        }
    }
    evaluate(&gates, &mut bits);
    let legal = ts.constraint().fold(!0, |a, x| a & read(&bits, x));
    (legal, read(&bits, ts.bad[0]))
}

fn explore(
    ts: &Transys,
    pc: &[Lit],
    data: &[Lit],
    stop: &impl Fn() -> bool,
) -> Option<GHashMap<Key, Vec<Value>>> {
    let init = |l: Lit| ts.init(l.var())?.try_constant();
    let start = location(pc, init)?;
    let values = data
        .chunks_exact(WIDTH)
        .map(|w| pack(w, init).map(Value::Constant))
        .collect::<Option<Vec<_>>>()?;
    let initial = (start, vec![None; values.len()]);
    // Keep a separate region for each small control value until a
    // larger value exposes a data word. Old regions remain in the union.
    let mut large = vec![false; values.len()];
    let mut states = GHashMap::default();
    states.insert(initial.clone(), values);
    let mut queue = VecDeque::from([initial]);
    let (legal, bad) = classify(ts, pc);
    let next = pc.iter().map(|&x| ts.next(x)).collect::<Vec<_>>();
    let after = data.iter().map(|&x| ts.next(x)).collect::<Vec<_>>();
    let mut sat = CaDiCaL::new();
    ts.load_trans(&mut sat, true);
    // Expose unconstrained data early, before it fragments the queue.
    for w in after.chunks_exact(WIDTH) {
        for &l in &w[..WIDTH / 2] {
            if !l.var().is_constant() {
                sat.set_polarity(l.var(), Some(l.polarity()));
            }
        }
    }
    let mut eq = Equalities::default();
    let mut excluded = Vec::new();
    let mut illegal = Vec::new();
    let mut budget = 2048usize;
    while let Some(key) = queue.pop_front() {
        let pos = key.0;
        if bad & (1 << pos) != 0 || stop() {
            return None;
        }
        // Coverage depends only on the successor. Keep blockers across
        // sources: join only weakens a region, and old regions stay in
        // the union even when we stop splitting a word. A widened source
        // is queued again to search the newly admitted states.
        let mut a = control(pc, pos).collect::<Vec<_>>();
        a.extend(eq.encode(&mut sat, data, &states[&key]));
        loop {
            budget = budget.checked_sub(1)?;
            if stop() {
                return None;
            }
            if !sat.solve_limited(&a, 10_000)? {
                break;
            }
            let dst = location(&next, |l| sat.sat_value(l))?;
            let mut block = control(&next, dst).map(|l| !l).collect::<Vec<_>>();
            if legal & (1 << dst) != 0 {
                let sample = after
                    .chunks_exact(WIDTH)
                    .map(|w| pack(w, |l| sat.sat_value(l)))
                    .collect::<Option<Vec<_>>>()?;
                let split = sample
                    .iter()
                    .zip(&mut large)
                    .map(|(&x, seen)| {
                        *seen |= x >= 16;
                        (!*seen).then_some(x)
                    })
                    .collect();
                let target = (dst, split);
                let changed = if let Some(old) = states.get_mut(&target) {
                    join(old, &sample)
                } else {
                    if states.len() >= 256 {
                        return None;
                    }
                    states.insert(
                        target.clone(),
                        sample.into_iter().map(Value::Constant).collect(),
                    );
                    true
                };
                for x in eq.encode(&mut sat, &after, &states[&target]) {
                    block.push(!x);
                    if !x.var().is_constant() {
                        sat.set_polarity(x.var(), Some(!x.polarity()));
                    }
                }
                excluded.push((target.clone(), states[&target].clone()));
                if changed && !queue.contains(&target) {
                    queue.push_back(target);
                }
            } else {
                illegal.push(dst);
            }
            sat.add_clause(&block);
        }
    }
    log::info!("IC3 checking {} regions of word equalities", states.len());
    // The only permanent restrictions on successors are the clauses
    // above. Validate each one before relying on an UNSAT answer.
    for (target, row) in excluded {
        if !covered(&row, states.get(&target)?) {
            return None;
        }
    }
    if !illegal.is_empty() {
        // Classification used simulation. Prove that no legal state at
        // any excluded location exists, without assuming reachability.
        let mut check = CaDiCaL::new();
        ts.load_trans(&mut check, true);
        for pos in illegal {
            let at = control(pc, pos).collect::<Vec<_>>();
            if stop() || check.solve_limited(&at, 10_000)? {
                return None;
            }
        }
    }
    // A legal transition out of the final union would satisfy every
    // exclusion. Recheck every final source, including widened ones,
    // without relying on queue order or on exhaustive one-hot encoding.
    for ((pos, _), row) in states.iter() {
        let mut source = control(pc, *pos).collect::<Vec<_>>();
        source.extend(eq.encode(&mut sat, data, row));
        if stop() || sat.solve_limited(&source, 10_000)? {
            return None;
        }
    }
    Some(states)
}

struct Layout {
    pc: Vec<Lit>,
    data: Vec<Lit>,
}

fn layout(ts: &Transys) -> Option<Layout> {
    let cone = ts
        .rel
        .fanins(ts.bad.iter().chain(ts.constraint.iter()).map(|l| l.var()));
    if ts.input().any(|v| cone.contains(&v)) {
        return None;
    }
    let (indices, other): (Vec<_>, Vec<_>) =
        (0..ts.latch.len()).partition(|&i| cone.contains(&ts.latch[i]));
    if !(2..=64).contains(&indices.len()) || other.is_empty() || !other.len().is_multiple_of(WIDTH)
    {
        return None;
    }
    let bits = |v: &[usize]| v.iter().map(|&i| ts.latch[i].lit()).collect::<Vec<_>>();
    let pc = bits(&indices);
    let data = bits(&other);
    location(&pc, |l| ts.init(l.var())?.try_constant())?;
    Some(Layout { pc, data })
}

fn prove(ts: &Transys, stop: &impl Fn() -> bool) -> Option<BlProof> {
    let Layout { pc, data } = layout(ts)?;
    let states = explore(ts, &pc, &data, stop)?;
    let mut proof = ts.clone();
    let mut terms = vec![];
    let mut cache = GHashMap::default();
    for ((pos, _), values) in states {
        let mut tests = control(&pc, pos).collect::<Vec<_>>();
        for (i, v) in values.into_iter().enumerate() {
            tests.push(*cache.entry((i, v)).or_insert_with(|| {
                let checks = conditions(&data, i, v, |a, b| proof.rel.new_xnor(a, b));
                proof.rel.new_and(checks)
            }));
        }
        terms.push(proof.rel.new_and(tests));
    }
    let inv = proof.rel.new_or(terms);
    let mut check = CaDiCaL::new();
    proof.load_trans(&mut check, true);
    if stop() || check.solve_limited(&[inv, ts.bad[0]], 5000)? {
        return None;
    }
    proof.load_init(&mut check);
    if stop() || check.solve_limited(&[!inv], 5000)? {
        return None;
    }
    proof.bad[0] = proof.rel.new_or([ts.bad[0], !inv]);
    Some(BlProof::new(proof))
}

fn eligible(ts: &Transys) -> bool {
    !ts.constraint.is_empty()
        && (128..=4096).contains(&ts.latch.len())
        && ts.input.len() >= ts.latch.len()
        && ts.rel.num_var() <= 60_000
        && ts.init.len() == ts.latch.len()
        && ts.init.values().all(|l| l.try_constant().is_some())
}

pub(in crate::ic3) fn candidate(ts: &Transys) -> bool {
    eligible(ts) && layout(ts).is_some()
}

impl IC3 {
    pub(in crate::ic3) fn word_partition_proof(&self) -> Option<BlProof> {
        if !self.cfg.adaptive || self.is_interrupted() || !eligible(&self.ots) {
            return None;
        }
        prove(&self.ots, &|| self.is_interrupted())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn excluded_words_must_imply_every_final_test() {
        use Value::{Class, Constant};
        let equal = [Class(0), Class(0)];
        let free = [Class(0), Class(1)];
        assert!(covered(&[Constant(5), Constant(5)], &equal));
        assert!(covered(&equal, &free));
        assert!(!covered(&free, &equal));
        assert!(!covered(&[Constant(5), Constant(4)], &equal));
        assert!(!covered(&equal, &[Constant(5), Constant(5)]));
        assert!(!covered(&free, &[Class(0), Class(2)]));
    }

    #[test]
    fn an_excluded_location_must_be_impossible_for_all_inputs() {
        let mut ts = Transys::new();
        let start = ts.new_var();
        let end = ts.new_var();
        let input = ts.new_var();
        ts.add_input(input);
        ts.add_latch(start, Some(Lit::TRUE), Lit::FALSE);
        ts.add_latch(end, Some(Lit::FALSE), Lit::TRUE);
        ts.bad.push(end.lit());
        let pc = [start.lit(), end.lit()];
        // Bypass layout's support filter. Simulation sees input = 0
        // and classifies end as illegal in both versions.
        ts.constraint.push(ts.rel.new_or([!end.lit(), input.lit()]));
        assert!(explore(&ts, &pc, &[], &|| false).is_none());
        ts.constraint[0] = !end.lit();
        assert!(explore(&ts, &pc, &[], &|| false).is_some());
    }

    #[test]
    fn weakening_preserves_shared_constants_and_never_joins_distinct_histories() {
        use Value::{Class, Constant};
        let mut values = [Constant(0), Constant(0), Constant(1), Constant(2)];
        assert!(join(&mut values, &[7, 7, 7, 2]));
        assert_eq!(values, [Class(0), Class(0), Class(2), Constant(2)]);
        assert!(!join(&mut values, &[9, 9, 8, 2]));
        assert!(join(&mut values, &[9, 8, 8, 2]));
        assert_eq!(values, [Class(0), Class(1), Class(2), Constant(2)]);
    }

    #[test]
    fn revisiting_a_destination_preserves_new_word_values() {
        let mut ts = Transys::new();
        let start = ts.new_var();
        let left = ts.new_var();
        let right = ts.new_var();
        let end = ts.new_var();
        let choose = ts.new_var();
        ts.add_input(choose);
        let take_left = ts.rel.new_and([start.lit(), choose.lit()]);
        let take_right = ts.rel.new_and([start.lit(), !choose.lit()]);
        ts.add_latch(start, Some(Lit::TRUE), Lit::FALSE);
        ts.add_latch(left, Some(Lit::FALSE), take_left);
        ts.add_latch(right, Some(Lit::FALSE), take_right);
        ts.add_latch(end, Some(Lit::FALSE), !start.lit());
        let pc = [start.lit(), left.lit(), right.lit(), end.lit()];
        let mut data = vec![];
        for k in 0..WIDTH {
            let v = ts.new_var();
            let next = if k == 0 {
                // The two paths enter the same location with 0 or 2^31.
                ts.rel.new_or([v.lit(), right.lit()])
            } else {
                v.lit()
            };
            ts.add_latch(v, Some(Lit::FALSE), next);
            data.push(v.lit());
        }
        ts.bad.push(Lit::FALSE);
        let regions = explore(&ts, &pc, &data, &|| false).unwrap();
        let covers = |x| {
            regions.iter().any(|((pos, _), v)| {
                *pos == 3 && (v[0] == Value::Constant(x) || v[0] == Value::Class(0))
            })
        };
        assert!(covers(0) && covers(1 << 31));
    }

    #[test]
    fn copied_words_may_vary_but_must_agree_before_the_comparison() {
        let mut ts = Transys::new();
        let ok = ts.new_var();
        let failed = ts.new_var();
        let mut input = vec![];
        for _ in 0..WIDTH {
            let v = ts.new_var();
            ts.add_input(v);
            input.push(v.lit());
        }
        let mut words = vec![];
        for _ in 0..2 {
            for &x in &input {
                let v = ts.new_var();
                ts.add_latch(v, Some(Lit::FALSE), x);
                words.push(v.lit());
            }
        }
        let diff = (0..WIDTH)
            .map(|j| ts.rel.new_xor(words[j], words[j + WIDTH]))
            .collect::<Vec<_>>();
        let mismatch = ts.rel.new_or(diff);
        ts.add_latch(ok, Some(Lit::TRUE), !mismatch);
        ts.add_latch(failed, Some(Lit::FALSE), mismatch);
        ts.bad.push(ts.rel.new_and([!ok.lit(), failed.lit()]));
        assert!(prove(&ts, &|| false).is_some());
        assert!(prove(&ts, &|| true).is_none());
        ts.next.insert(words[0].var(), !input[0]);
        assert!(prove(&ts, &|| false).is_none());
    }
}
