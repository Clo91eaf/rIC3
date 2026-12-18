//! Project a multi-cycle decoder onto queue control and the selected
//! instruction. A successful projection only supplies candidate clauses.
use super::*;
use crate::{
    Engine, McResult,
    frontend::{Frontend, aig::AigFrontend},
    ic3::IC3Config,
    transys::TransysIf,
};

// The error cone includes a multiplexer with three valid bits and a
// fallback input. Its address is the read pointer. The write pointer
// changes with a request and has nearly the same support as the request
// counter. Only consider candidates outside the instruction decoder.
fn locate(d: &mut Circuit, on: &Step, enable: Wire) -> Option<Decoder> {
    let n = on.next.len() - 1;
    let deps = d.support(on.bad);
    let ctr = on.cons.iter().map(|&c| d.support(c)).find(|s| {
        s.len() <= 9 && s.iter().any(|&v| v > n && deps.contains(&v)) && s.iter().any(|&v| v <= n)
    })?;
    let request = only(ctr.iter().copied().filter(|&v| v > n && deps.contains(&v)))?;
    let req: Set = ctr
        .into_iter()
        .filter(|&v| v <= n)
        .flat_map(|v| d.support(on.next[v]))
        .collect();
    let cone = d.cone([on.bad]);
    if cone.len() > 32768 {
        return None;
    }
    let mut size = vec![0u8; d.gates.len()];
    for j in cone {
        let [x, y] = d.gates[j].map(index);
        if size[x] > 6 || size[y] > 6 {
            size[j] = 7;
            continue;
        }
        let gate = Circuit::leaf(j);
        let s = d.support(gate);
        size[j] = s.len().min(7) as u8;
        if s.len() != 6 || s.contains(&request) || s.iter().filter(|&&v| v <= n).count() != 5 {
            continue;
        }
        for mux in [gate, gate ^ 1] {
            let test = d.and(mux, Circuit::leaf(request));
            let Some((rd, mut valid, pin)) = recognize::select(d, n, test) else {
                continue;
            };
            if pin != request || !d.support(on.next[valid[0]]).contains(&request) {
                continue;
            }
            let vg = d.support(on.next[valid[0]]);
            if vg.len() > 2048 {
                return None;
            }
            let wr: Vec<_> = vg
                .difference(&req)
                .copied()
                .filter(|&i| {
                    if i > n || deps.contains(&i) {
                        return false;
                    }
                    let sup = d.support(on.next[i]);
                    sup.contains(&request)
                        && sup.contains(&i)
                        && sup.symmetric_difference(&req).count() <= 40
                })
                .collect();
            let Ok(mut wr) = <[usize; 2]>::try_from(wr) else {
                continue;
            };
            if d.first_bit(&on.next, &rd)? == 1 {
                valid.swap(1, 2)
            }
            if d.first_bit(&on.next, &wr)? == 1 {
                wr.swap(0, 1)
            }
            return recognize::decode(d, &on.next, enable, &on.cons, wr, valid, request);
        }
    }
    None
}

// A bound violation tests three adjacent high bits of a counter.
pub(super) fn counter(d: &Circuit, on: &Step) -> Option<[usize; 3]> {
    let mut high: [usize; 3] = d
        .distances([on.bad])
        .into_iter()
        .take_while(|&(_, dist)| dist <= 3)
        .map(|p| p.0)
        .collect::<Vec<_>>()
        .try_into()
        .ok()?;
    if high.iter().any(|&v| v >= on.next.len()) {
        return None;
    }
    high.sort_by_key(|&v| std::cmp::Reverse(d.support(on.next[v]).len()));
    Some(high)
}

// Each less significant counter bit drops the dependency on the
// preceding one. Phase bits share the whole update cone. Keep the
// closest remaining state as well as the clock and error flags.
fn controls(d: &Circuit, on: &Step, f: &Step, enable: Wire, dec: &Decoder) -> Option<Vec<usize>> {
    let n = on.next.len() - 1;
    let mut control = Set::from_iter(dec.control.iter().copied());
    let high = counter(d, on)?;
    let common = d.support(on.next[high[0]]);
    let mut less = common.clone();
    for &v in &high {
        if d.support(on.next[v]) != less {
            return None;
        }
        less.remove(&v);
    }
    let close = d.distances([on.next[high[0]]]);
    let low =
        only(close.iter().filter_map(|&(v, k)| {
            (k <= 10 && v <= n && d.support(on.next[v]) == less).then_some(v)
        }))?;
    let phase: Vec<_> = close
        .iter()
        .filter_map(|&(v, k)| {
            (k <= 10 && v <= n && v != high[0] && d.support(on.next[v]) == common).then_some(v)
        })
        .collect();
    if phase.len() != 3 {
        return None;
    }
    let extra = close.iter().find_map(|&(v, _)| {
        (v <= n && !control.contains(&v) && !high.contains(&v) && v != low && !phase.contains(&v))
            .then_some(v)
    })?;
    control.extend(high);
    control.insert(low);
    control.extend(phase);
    control.insert(extra);
    control.extend(
        d.distances([enable])
            .into_iter()
            .map(|p| p.0)
            .filter(|&j| j <= n)
            .take(3),
    );
    control.extend(d.support(f.bad).into_iter().filter(|&v| v <= n));
    Some(control.into_iter().collect())
}

// Order the variable bits of a halfword by how many decoder gates
// depend on them. Reject ambiguous matches across queue positions.
fn operands(d: &Circuit, op: Wire, xs: &[usize], cone: &[usize]) -> Option<Vec<(usize, usize)>> {
    let tt = d.table(op, xs);
    let mut all = usize::MAX;
    let mut any = 0;
    for (i, &b) in tt.iter().enumerate() {
        if b {
            all &= i;
            any |= i
        }
    }
    let mut vars = Vec::new();
    for (j, &x) in xs.iter().enumerate() {
        if (all ^ any) >> j & 1 == 0 {
            continue;
        }
        let width = cone
            .iter()
            .filter(|&&g| d.support(Circuit::leaf(g)).contains(&x))
            .count();
        vars.push((width, x));
    }
    vars.sort_unstable();
    if any == 0 || vars.len() != 6 || vars.windows(2).any(|p| p[0].0 == p[1].0) {
        return None;
    }

    Some(vars)
}

// Fix the queue control and counters to expose the decoder function
// for each address. Satisfying rows of a small truth table separate
// fixed opcode bits from operands without assuming any latch ordering.
fn predicates(
    d: &mut Circuit,
    m: &Decoder,
    on: &Step,
    control: &[usize],
    state: &[Wire],
    next: &[Wire],
) -> Option<[[Wire; 7]; 2]> {
    let mut out = [[0; 7]; 2];
    let mut signature = None;
    let top = counter(d, on)?;
    for slot in 0..3 {
        for half in 0..2 {
            let mut set = top.to_vec();
            set.extend(m.valid);
            let addr = [m.rd[0], m.rd[1], m.offset];
            let pos = slot | (half << 2);
            for (j, &v) in addr.iter().enumerate() {
                if pos >> j & 1 != 0 {
                    set.push(v)
                }
            }
            let op = d.specialize(&[on.bad], control, &set)[0];
            let xs: Vec<_> = d.support(op).into_iter().collect();
            if xs.len() != 16
                || xs.iter().any(|&i| i >= state.len())
                || !m.data[slot][half].iter().all(|i| xs.contains(i))
            {
                return None;
            }
            let cone = d.cone([op]);
            if cone.len() > 512 {
                return None;
            }
            let vars = operands(d, op, &xs, &cone)?;
            let sig: Vec<_> = vars.iter().map(|p| p.0).collect();
            if signature.replace(sig.clone()).is_some_and(|v| v != sig) {
                return None;
            }
            for (output, s) in out.iter_mut().zip([state, next]) {
                let mut map = std::collections::BTreeMap::from([(0, 0)]);
                for &v in &xs {
                    map.insert(v, s[v]);
                }
                for &g in &cone {
                    let [a, b] = d.gates[g].map(|x| map[&index(x)] ^ (x & 1));
                    map.insert(g, d.and(a, b));
                }
                let mut sel = map[&index(op)] ^ (op & 1);
                for (j, &v) in addr.iter().enumerate() {
                    sel = d.and(sel, s[v] ^ (1 ^ ((pos >> j) & 1) as Wire));
                }
                output[0] = d.or(output[0], sel);
                for (y, &(_, v)) in output[1..].iter_mut().zip(&vars) {
                    let t = d.and(sel, s[v]);
                    *y = d.or(*y, t);
                }
            }
        }
    }
    Some(out)
}

// Leave omitted latches free to change every cycle. Preserve the
// selected instruction predicates across cycles by adding summary
// latches tied to their definitions both now and at the next step.
fn project_ts(
    d: &Circuit,
    init: &[Wire],
    control: &[usize],
    extras: [Wire; 7],
    updates: [Wire; 7],
    w: &Step,
    cons: &[Wire],
    bad: Wire,
) -> Option<Transys> {
    let next: Vec<_> = control.iter().map(|&j| w.next[j]).chain(updates).collect();
    let roots: Vec<_> = next
        .iter()
        .chain(cons)
        .chain(&extras)
        .copied()
        .chain([bad])
        .collect();
    let cone = d.cone(roots.iter().copied());
    let mut used = vec![false; d.leaves + 1];
    for x in roots
        .into_iter()
        .chain(cone.iter().flat_map(|&v| d.gates[v]))
    {
        if index(x) <= d.leaves {
            used[index(x)] = true;
        }
    }
    let mut a = Aig::new();
    let mut map = vec![Lit::FALSE; d.gates.len()];
    for &v in control {
        used[v] = false
    }
    for (i, &present) in used.iter().enumerate().skip(1) {
        if present {
            map[i] = Lit::from(a.new_input())
        }
    }
    let latch: Vec<_> = next.iter().map(|_| a.new_leaf_node()).collect();
    for (&v, &l) in control.iter().zip(&latch) {
        map[v] = Lit::from(l)
    }
    let read = |m: &[Lit], x: Wire| m[index(x)].not_if(x & 1 != 0);
    for j in cone {
        map[j] = a.trivial_new_ands_node(d.gates[j].map(|x| read(&map, x)).into_iter())
    }
    for (i, &l) in latch.iter().enumerate() {
        let b = control
            .get(i)
            .map(|&v| init[v])
            .filter(|&v| v < 2)
            .map(|v| Lit::constant(v == 1));
        a.add_latch(l, read(&map, next[i]), b);
    }
    a.bads.push(read(&map, bad));
    for &c in cons {
        a.constraints.push(read(&map, c))
    }
    for (&l, &x) in latch[control.len()..].iter().zip(&extras) {
        let (l, r) = (Lit::from(l), read(&map, x));
        for pair in [[l, !r], [!l, r]] {
            let diff = a.trivial_new_ands_node(pair.into_iter());
            a.constraints.push(!diff);
        }
    }
    let (ts, _) = AigFrontend::new(a).ts();
    (ts.latch.len() == latch.len()).then_some(ts)
}

pub(super) fn prove(
    engine: &IC3,
    d: &mut Circuit,
    on: &Step,
    f: &Step,
    w: &Step,
    enable: Wire,
    start: &[Wire],
    state: &[Wire],
) -> Option<(Wire, usize)> {
    if engine.is_interrupted() {
        return None;
    }
    counter(d, on)?;
    let m = locate(d, on, enable)?;

    let ctl = controls(d, on, f, enable, &m)?;
    if ctl.len() > 128 {
        return None;
    }

    let [current, updates] = predicates(d, &m, on, &ctl, state, &w.next)?;
    let inv = m.matches(d, state);
    let ok = m.matches(d, &w.next);
    let fail = d.or(f.bad, w.bad);
    let bad = d.or(fail, ok ^ 1);
    let mut cons: Vec<_> = f
        .cons
        .iter()
        .chain(&w.cons)
        .copied()
        .filter(|&x| x != 1)
        .collect();
    cons.push(inv);
    let ts = project_ts(d, start, &ctl, current, updates, w, &cons, bad)?;

    let mut map = vec![None; ts.rel.num_var()];
    for (v, x) in ts
        .latch()
        .zip(ctl.iter().copied().map(Circuit::leaf).chain(current))
    {
        map[usize::from(v)] = Some(x)
    }
    let mut cfg = IC3Config {
        adaptive: true,
        ..Default::default()
    };
    if engine.is_interrupted() {
        return None;
    }
    cfg.time_limit = Some(engine.cfg.time_limit.map_or(30, |t| {
        t.saturating_sub(engine.statistic.time.time().as_secs())
            .min(30)
    }));
    let mut ic3 = IC3::new(cfg, ts, Default::default());
    ic3.set_ctrl(engine.ctrl.clone());
    if !matches!(ic3.check()[0], McResult::UNSAT) {
        return None;
    }
    let mut root = inv;
    let cubes = ic3.invariant();
    for c in &cubes {
        let mut hit = 1;
        for &l in c.iter() {
            let x = map[usize::from(l.var())]?;
            hit = d.and(hit, x ^ (!l.polarity() as Wire));
        }
        root = d.and(root, hit ^ 1);
    }
    Some((root, cubes.len()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn match_operands_by_logic_and_reject_ties() {
        let mut d = Circuit::new(16);
        for xs in [
            (1..=16).collect::<Vec<_>>(),
            (1..=16).rev().collect::<Vec<_>>(),
        ] {
            let x = |j: usize| Circuit::leaf(xs[j]);
            // At least one of the first two bits must be high. The remaining
            // four operands can vary independently when that condition holds.
            let pair = d.or(x(0), x(1));
            let mut op = d.and(pair, x(7));
            for j in 2..6 {
                let term = d.or(x(j), x(j + 6));
                op = d.and(op, term);
            }
            for j in (6..16).filter(|&i| i != 7) {
                op = d.and(op, x(j));
            }
            let classify = |d: &Circuit, q| operands(d, q, &xs, &d.cone([q]));
            assert!(classify(&d, op).is_none());
            let split = d.or(x(0), x(6));
            let op = d.and(op, split);
            let vars = classify(&d, op).unwrap();
            assert_eq!(
                vars.into_iter().map(|p| p.1).collect::<Set>(),
                Set::from_iter(xs[..6].iter().copied())
            );
        }
    }

    #[test]
    fn tie_summary_to_omitted_state() {
        let mut d = Circuit::new(8);
        let row: Vec<_> = (0..=8).map(Circuit::leaf).collect();
        let w = Step {
            next: row.clone(),
            bad: 0,
            cons: vec![],
        };
        let extra: [Wire; 7] = row[2..].try_into().unwrap();
        let bad = d.and(row[1], row[2]);
        let ts = project_ts(&d, &row, &[1], extra, extra, &w, &[], bad).unwrap();
        assert_eq!(ts.latch.len(), 8);
        assert_eq!(ts.input.len(), 7);
        let mut sat = cadical::CaDiCaL::new();
        sat.new_var_to(ts.max_var());
        sat.add_clause(&[Lit::TRUE]);
        for v in ts.rel.fanins(ts.constraint().map(|c| c.var())) {
            for c in &ts.rel[v] {
                sat.add_clause(c)
            }
        }
        for c in ts.constraint() {
            sat.add_clause(&[c]);
        }
        for (v, i) in ts.latch().skip(1).zip(ts.input()) {
            let l = v.lit();
            let r = i.lit();
            assert!(sat.solve(&[l, r]));
            assert!(sat.solve(&[!l, !r]));
            assert!(!sat.solve(&[l, !r]));
            assert!(!sat.solve(&[!l, r]));
            assert_eq!(ts.next(l), r);
        }
    }
}
