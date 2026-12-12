//! Turn a small forward search into a candidate inductive invariant.
//! The action decoder may miss transitions. Only SAT on the original
//! system can establish coverage of initial states, safety and closure.
use super::{
    Encoding, State,
    regions::{Region, flood},
};
use crate::{
    BlProof,
    ic3::IC3,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
};
use cadical::CaDiCaL;
use giputils::hash::GHashMap;
use logicrs::{Lit, satif::Satif};

// Sorted masks with a common prefix split into contiguous halves. Share
// the suffix decisions between all control positions.
fn decision(
    ts: &mut Transys,
    data: &[Lit],
    masks: &[u128],
    nodes: &mut GHashMap<(Lit, Lit, Lit), Lit>,
) -> Lit {
    if masks.is_empty() {
        return Lit::FALSE;
    }
    let Some((&bit, rest)) = data.split_last() else {
        return Lit::TRUE;
    };
    let split = masks.partition_point(|m| m & (1 << rest.len()) == 0);
    let lo = decision(ts, rest, &masks[..split], nodes);
    let hi = decision(ts, rest, &masks[split..], nodes);
    if lo == hi {
        return lo;
    }
    *nodes
        .entry((bit, lo, hi))
        .or_insert_with(|| ts.rel.new_ite(bit, hi, lo))
}

fn candidate(
    ts: &mut Transys,
    enc: &Encoding,
    start: State,
    stop: &impl Fn() -> bool,
) -> Option<Lit> {
    let mut seen = GHashMap::<u128, Region>::default();
    let mut work = vec![start];
    let mut budget = 50_000usize;
    while let Some(state @ (i, z)) = work.pop() {
        if seen.get(&z).is_some_and(|r| r.has(i)) {
            continue;
        }
        if stop() || work.len() > 100_000 {
            return None;
        }
        budget = budget.checked_sub(1)?;
        let region = flood(state, &enc.forward, &mut work);
        seen.entry(z).or_default().merge(region);
    }
    let vars: Vec<_> = ts.latch().map(|v| v.lit()).collect();
    let data: Vec<_> = enc.data.iter().map(|&i| vars[i]).collect();
    let mut nodes = GHashMap::default();
    let mut cases = vec![];
    for &i in &enc.control {
        if stop() || nodes.len() > 32_768 {
            return None;
        }
        let mut masks: Vec<_> = seen
            .iter()
            .filter_map(|(&m, r)| r.has(i).then_some(m))
            .collect();
        masks.sort_unstable();
        let predicate = decision(ts, &data, &masks, &mut nodes);
        if predicate != Lit::FALSE {
            cases.push(ts.rel.new_and([vars[i], predicate]));
        }
    }
    Some(ts.rel.new_or(cases))
}

pub(super) fn verify(
    ts: &Transys,
    inv: Lit,
    control: &[usize],
    stop: &impl Fn() -> bool,
) -> Option<()> {
    let mut base = CaDiCaL::new();
    ts.load_init(&mut base);
    ts.load_trans(&mut base, true);
    if stop() || base.solve_limited(&[!inv], 5000)? {
        return None;
    }
    let mut u = TransysUnroll::new(ts);
    u.unroll();
    let mut step = CaDiCaL::new();
    u.load_trans(&mut step, 0, true);
    step.add_clause(&[inv]);
    if step.solve_limited(&[ts.bad[0]], 5000)? {
        return None;
    }
    u.load_trans(&mut step, 1, true);
    step.add_clause(&[!u.lit_next(inv, 1)]);
    // Partition by control literal. Check the residual too, without
    // assuming that the controls are exhaustive or mutually exclusive.
    let vars: Vec<_> = ts.latch().map(|v| v.lit()).collect();
    for &i in control {
        if stop() || step.solve_limited(&[vars[i]], 50000)? {
            return None;
        }
        step.add_clause(&[!vars[i]]);
    }
    (!step.solve_limited(&[], 5000)?).then_some(())
}

impl IC3 {
    pub(in crate::ic3) fn explicit_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive || ts.latch.len() > 96 || self.is_interrupted() {
            return None;
        }
        let enc = Encoding::infer(ts)?;
        if enc.data.len() > 32 {
            return None;
        }
        let initial = ts
            .latch()
            .map(|v| ts.init(v)?.try_constant())
            .collect::<Option<Vec<_>>>()?;
        let start = enc.pack(&initial)?;
        let mut proof = ts.clone();
        let stop = || self.is_interrupted();
        let inv = candidate(&mut proof, &enc, start, &stop)?;
        verify(&proof, inv, &enc.control, &stop)?;
        proof.bad[0] = proof.rel.new_or([ts.bad[0], !inv]);
        Some(BlProof::new(proof))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closure_requires_a_base_safe_states_and_all_successors() {
        let mut ts = Transys::new();
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(x, Some(Lit::FALSE), !x.lit());
        ts.add_latch(y, Some(Lit::FALSE), !y.lit());
        ts.bad.push(ts.rel.new_xor(x.lit(), y.lit()));
        let bits = [x.lit(), y.lit()];
        let mut nodes = GHashMap::default();
        let inv = decision(&mut ts, &bits, &[0, 3], &mut nodes);
        let stop = || false;
        assert!(verify(&ts, inv, &[0], &stop).is_some());
        assert!(verify(&ts, inv, &[0], &|| true).is_none());
        let no_base = decision(&mut ts, &bits, &[3], &mut nodes);
        assert!(verify(&ts, no_base, &[0], &stop).is_none());
        let unsafe_set = decision(&mut ts, &bits, &[0, 1, 2, 3], &mut nodes);
        assert!(verify(&ts, unsafe_set, &[0], &stop).is_none());
        // A missing move from 00 is only visible in the residual query.
        let missing = decision(&mut ts, &bits, &[0], &mut nodes);
        assert!(verify(&ts, missing, &[0], &stop).is_none());
        ts.next.insert(y, y.lit());
        assert!(verify(&ts, inv, &[0], &stop).is_none());
    }
}
