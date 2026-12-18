//! Construct a conjecture on paired transitions. No rewrite here is trusted
//! until the lifted clauses pass the original-model check.
use aig::Aig;
use anyhow::{Context, Result, ensure};
use giputils::hash::{GHashMap, GHashSet};
use logicrs::{Lbool, Lit, Var};

// Recognize a clock tied to a toggling latch, and inputs tied to a shared
// internal signal. All indices in the proof refer to original latch order.
struct Clock {
    clock_input: usize,
    tied_inputs: Vec<usize>,
    source_variable: usize,
    phase: Vec<i32>,
}

pub(super) fn screen(ts: &crate::transys::Transys, src: &Aig) -> Option<bool> {
    let clock = detect_clock(src).ok()?;
    super::screen::plausible(ts, clock.clock_input, &clock.phase)
}

pub(crate) fn candidate(src: &Aig) -> bool {
    src.bads.len() == 1
        && src.constraints.len() >= 3
        && src.justice.is_empty()
        && src.latchs.len() >= 4096
        && detect_clock(src).is_ok()
}

fn detect_clock(src: &Aig) -> Result<Clock> {
    let mut clock = None;
    let mut ties: GHashMap<Var, Vec<usize>> = GHashMap::default();
    for &c in &src.constraints {
        let Some((a, b)) = src.is_xor(c.var()) else {
            continue;
        };
        if (a.polarity() == b.polarity()) == c.polarity() {
            continue;
        }
        let Some(i) = src.inputs.iter().position(|&v| v == a.var()) else {
            continue;
        };
        if src.nodes[*b.var()].is_and() {
            ties.entry(b.var()).or_default().push(i + 1);
        } else if let Some(j) = src.latchs.iter().position(|l| {
            l.input == b.var() && l.next == !l.input.lit() && l.init == Some(Lit::FALSE)
        }) {
            clock = Some((i + 1, j + 1));
        }
    }
    let (clock_input, toggle) = clock.context("expected a low-starting alternating clock")?;
    let mut phase = vec![-(toggle as i32)];
    for (j, l) in src.latchs.iter().enumerate() {
        if l.next == src.inputs[clock_input - 1].lit() && l.init == Some(Lit::TRUE) {
            phase.push(j as i32 + 1);
        }
    }
    let (source, tied_inputs) = ties
        .into_iter()
        .filter(|(_, v)| v.len() > 1)
        .max_by_key(|(k, v)| (v.len(), **k))
        .context("expected shared input equality constraints")?;
    Ok(Clock {
        clock_input,
        tied_inputs,
        source_variable: *source as usize,
        phase,
    })
}

// A frequent top-level conjunct is a candidate reset guard. Only use
// literals established by simulation and preserved after substitution.
fn reset_guards(pair: &Aig, keep: &[bool], state: &[Option<Lit>]) -> Vec<i32> {
    let mut count = GHashMap::<Lit, usize>::default();
    let mut n = 0;
    for (l, &live) in pair.latchs.iter().zip(keep) {
        if !live {
            continue;
        }
        n += 1;
        let mut terms = factors(pair, l.next);
        terms.sort_unstable();
        terms.dedup();
        for term in terms {
            *count.entry(term).or_default() += 1;
        }
    }
    let mut guards = vec![];
    for (j, l) in pair.latchs.iter().enumerate() {
        let Some(value) = state[j].and_then(|v| v.try_constant()) else {
            continue;
        };
        if count.get(&Lit::new(l.input, value)).copied().unwrap_or(0) > n / 2 {
            guards.push(if value { j as i32 + 1 } else { -(j as i32 + 1) });
        }
    }
    guards
}

#[derive(Debug)]
struct Event {
    fields: Vec<usize>,
    occupied: usize,
    write: Vec<usize>,
    tag: Vec<usize>,
}

// Search shallow fanins in order of distance to the queried updates.
// Bound the number of SAT candidates independently of the datapath width.
fn nearby(a: &Aig, roots: &[Lit], original: &[usize]) -> Vec<usize> {
    let mut distance = vec![usize::MAX; a.nodes.len()];
    let mut todo = roots.to_vec();
    for depth in 0..=16 {
        for l in std::mem::take(&mut todo) {
            let v = *l.var() as usize;
            if distance[v] != usize::MAX {
                continue;
            }
            distance[v] = depth;
            let node = a.nodes[*l.var()];
            if node.is_and() {
                todo.extend([node.fanin0(), node.fanin1()]);
            }
        }
    }
    let mut found: Vec<_> = a
        .latchs
        .iter()
        .zip(original)
        .filter_map(|(l, &j)| {
            let d = distance[*l.input as usize];
            (d != usize::MAX).then_some((d, j))
        })
        .collect();
    found.sort_unstable();
    found.into_iter().take(128).map(|(_, j)| j).collect()
}

// Look for a violation A & !B, then try to preserve the implication A -> B.
// If B is present now but absent next, all legitimate fields must clear.
// On the remaining failures, intersect the forced positive state literals
// to obtain a candidate delayed write. Validate this guess on the original
// circuit after IC3 has supplied the missing inductive clauses.
fn infer(model: &Aig, original: &[usize], bad: Lit) -> Result<Event> {
    use crate::transys::{Transys, TransysIf};
    use logicrs::satif::Satif;
    let ts = Transys::from_aig(model, false);
    let mut sat = crate::gipsat::DagCnfSolver::new(&ts.rel);
    let x = |j| ts.latch[original.binary_search(&j).unwrap()].lit();
    let roots = nearby(model, &[bad], original);
    ensure!(sat.solve(&[bad]), "no first-frame error to explain");
    let positive: Vec<_> = roots
        .iter()
        .copied()
        .filter(|&j| !sat.solve(&[bad, !x(j)]))
        .collect();
    let negative: Vec<_> = roots
        .iter()
        .copied()
        .filter(|&j| !sat.solve(&[bad, x(j)]))
        .collect();
    for &field in &positive {
        let a = x(field);
        for &occupied in &negative {
            let b = x(occupied);
            if sat.solve(&[b, !ts.next(b), ts.next(a)]) {
                continue;
            }
            let near = nearby(model, &[ts.next(a), ts.next(b)], original);
            let mut fields: Vec<_> = near
                .iter()
                .copied()
                .filter(|&j| j != occupied && !sat.solve(&[b, !ts.next(b), ts.next(x(j))]))
                .collect();
            if !fields.contains(&field) {
                continue;
            }
            let mut query = vec![!ts.next(b), ts.next(a)];
            query.extend(fields.iter().map(|&k| !x(k)));
            if !sat.solve(&query) {
                continue;
            }
            let mut write: Vec<_> = near
                .iter()
                .copied()
                .filter(|&k| {
                    query.push(!x(k));
                    let must = !sat.solve(&query);
                    query.pop();
                    must
                })
                .collect();
            if write.is_empty() || write.len() > 16 {
                continue;
            }
            // Filter until every retained implication is preserved by
            // the others and the delayed write. A failed field may have
            // hidden failures of other fields in the preceding round.
            let mut follows = |k, from: &[usize]| {
                let mut q = vec![!ts.next(b), ts.next(x(k))];
                q.extend(from.iter().map(|&i| !x(i)));
                write.iter().all(|&i| {
                    q.push(!x(i));
                    let safe = !sat.solve(&q);
                    q.pop();
                    safe
                })
            };
            loop {
                let prev = fields.clone();
                fields.retain(|&k| follows(k, &prev));
                if prev == fields {
                    break;
                }
            }
            if !fields.contains(&field) {
                continue;
            }
            // Remove distant fields when the rest can stand on their own.
            for j in (0..fields.len()).rev() {
                if fields[j] == field {
                    continue;
                }
                let mut smaller = fields.clone();
                smaller.remove(j);
                if smaller.iter().all(|&k| follows(k, &smaller)) {
                    fields = smaller;
                }
            }
            // Keep an existing pair of jointly decoded bits together.
            write.sort_unstable();
            let mut tag = vec![];
            for node in model.nodes.iter().filter(|n| n.is_and()) {
                let (lo, hi) = node.fanin();
                if !lo.polarity() || !hi.polarity() {
                    continue;
                }
                if let Some(&j) = write.iter().find(|&&k| x(k) == hi)
                    && let Some(&i) = write.iter().find(|&&k| x(k) == lo)
                {
                    tag = vec![j, i];
                    write.retain(|k| !tag.contains(k));
                    break;
                }
            }
            return Ok(Event {
                fields,
                occupied,
                write,
                tag,
            });
        }
    }
    anyhow::bail!("no delayed write explains the first-frame violation")
}

struct Builder {
    aig: Aig,
    ands: GHashMap<(Lit, Lit), Lit>,
}

impl Builder {
    fn new(inputs: usize, state: &[Option<Lit>]) -> Self {
        let mut aig = Aig::new();
        for _ in 0..inputs {
            aig.new_input();
        }
        for &init in state {
            aig.new_latch(Lit::FALSE, init);
        }
        Self {
            aig,
            ands: Default::default(),
        }
    }

    // Copy only requested cones. Visit the higher-numbered fanin first
    // to keep numbering stable across ASCII and binary AIGER.
    fn copy(&mut self, src: &Aig, map: &mut [Lit], root: Lit) -> Result<Lit> {
        let mut todo = vec![root.var()];
        while let Some(&v) = todo.last() {
            if !map[*v as usize].is_none() {
                todo.pop();
                continue;
            }
            let node = src.nodes[*v];
            ensure!(node.is_and(), "unmapped leaf");
            let (lo, hi) = node.fanin();
            let mut get = |l: Lit| {
                let a = map[*l.var() as usize];
                if a.is_none() {
                    todo.push(l.var());
                    None
                } else {
                    Some(a.not_if(!l.polarity()))
                }
            };
            let Some(a) = get(hi) else { continue };
            let Some(b) = get(lo) else { continue };
            let key = if a < b { (a, b) } else { (b, a) };
            map[*v as usize] = *self
                .ands
                .entry(key)
                .or_insert_with(|| self.aig.new_and_node(a, b));
        }
        Ok(map[*root.var() as usize].not_if(!root.polarity()))
    }
}

fn specialize(
    src: &Aig,
    hints: Option<&Clock>,
    init: &[Option<Lit>],
    fixed: &[i32],
    keep: &[bool],
) -> Result<Aig> {
    let n = src.inputs.len();
    let steps = if hints.is_some() { 2 } else { 1 };
    let mut out = Builder::new(n * steps, init);
    let mut state: Vec<_> = out.aig.latchs.iter().map(|l| l.input.lit()).collect();
    for &j in fixed {
        state[j.unsigned_abs() as usize - 1] = Lit::constant(j > 0);
    }
    for t in 0..steps {
        let mut map = vec![Lit::NONE; src.nodes.len()];
        map[0] = Lit::FALSE;
        for (i, &v) in src.inputs.iter().enumerate() {
            map[*v as usize] = out.aig.inputs[n * t + i].lit();
        }
        for (l, &v) in src.latchs.iter().zip(&state) {
            map[*l.input as usize] = v;
        }
        if let Some(h) = hints {
            map[*src.inputs[h.clock_input - 1] as usize] = Lit::constant(t == 1);
            let source = out.copy(src, &mut map, Var::new(h.source_variable).lit())?;
            for &i in &h.tied_inputs {
                map[*src.inputs[i - 1] as usize] = source;
            }
        }
        let properties = |out: &mut Builder, map: &mut [Lit]| -> Result<()> {
            for &c in &src.constraints {
                let c = out.copy(src, map, c)?;
                out.aig.constraints.push(c);
            }
            for &b in &src.bads {
                let b = out.copy(src, map, b)?;
                out.aig.bads.push(b);
            }
            Ok(())
        };
        if hints.is_some() {
            properties(&mut out, &mut map)?;
        }
        for (j, l) in src.latchs.iter().enumerate() {
            if keep[j] {
                state[j] = out.copy(src, &mut map, l.next)?;
            }
        }
        if hints.is_none() {
            properties(&mut out, &mut map)?;
        }
    }
    for (l, next) in out.aig.latchs.iter_mut().zip(state) {
        l.next = next;
    }
    Ok(out.aig)
}

fn simulate(a: &Aig, state: &[Option<Lit>]) -> Vec<Option<Lit>> {
    let state: Vec<_> = state
        .iter()
        .map(|x| {
            x.and_then(|e| e.try_constant())
                .map(Lbool::from)
                .unwrap_or_default()
        })
        .collect();
    let values = a.ternary_simulate(&vec![Lbool::NONE; a.inputs.len()], &state);
    a.latchs
        .iter()
        .map(|l| {
            let v = values[*l.next.var()].not_if(!l.next.polarity());
            Option::<bool>::from(v).map(Lit::constant)
        })
        .collect()
}

fn cone(a: &Aig) -> Vec<bool> {
    let roots: Vec<_> = a
        .bads
        .iter()
        .chain(&a.constraints)
        .map(|l| l.var())
        .collect();
    let seen = a.coi(&roots);
    a.latchs.iter().map(|l| seen.contains(&l.input)).collect()
}

fn facts(state: &[Option<Lit>], keep: &[bool]) -> Vec<i32> {
    state
        .iter()
        .enumerate()
        .filter_map(|(i, v)| {
            let bit = v.and_then(|v| v.try_constant())?;
            keep[i].then_some((i as i32 + 1) * if bit { 1 } else { -1 })
        })
        .collect()
}

fn preserved(a: &Aig, keep: &[bool]) -> Vec<i32> {
    let fixed: Vec<_> = a
        .latchs
        .iter()
        .map(|l| l.init.filter(|&x| x == l.next))
        .collect();
    facts(&fixed, keep)
}

pub struct Projection {
    event: Event,
    pub model: Aig,
    pub original: Vec<usize>,
    prefix: Vec<i32>,
    steady: Vec<i32>,
}

pub fn project(src: &Aig) -> Result<Projection> {
    ensure!(src.bads.len() == 1, "expected one bad property");
    let h = detect_clock(src)?;
    log::debug!(
        "clock input {} tied inputs {:?} phase {:?}",
        h.clock_input,
        h.tied_inputs,
        h.phase
    );
    let init: Vec<_> = src.latchs.iter().map(|l| l.init).collect();
    let all = vec![true; init.len()];
    let mut phase = h.phase.clone();
    let pair = loop {
        let pair = specialize(src, Some(&h), &init, &phase, &all)?;
        let mut added = preserved(&pair, &all);
        added.retain(|j| !phase.contains(j));
        if added.is_empty() {
            break pair;
        }
        phase.extend(added);
    };
    let keep = cone(&pair);
    let one = simulate(&pair, &init);
    let two = simulate(&pair, &one);
    let mut prefix = facts(&one, &keep);
    prefix.extend(&phase);
    let mut fixed = preserved(&pair, &keep);
    let reset = reset_guards(&pair, &keep, &two);
    log::debug!("reset guards {reset:?}");
    fixed.extend(&reset);
    let first = specialize(&pair, None, &two, &fixed, &keep)?;
    let mut steady = preserved(&first, &keep);
    ensure!(
        reset.iter().all(|j| steady.contains(j)),
        "reset did not stabilize"
    );
    fixed.extend(&steady);
    steady.extend(phase);
    let mut post = specialize(&pair, None, &two, &fixed, &keep)?;
    post.constraints.retain(|&c| c != Lit::TRUE);
    post.constraints.sort_unstable();
    post.constraints.dedup();
    let first_bad = post.bads[0];
    post.bads = vec![post.new_or_node(post.bads[0], post.bads[1])];
    let kept = cone(&post);
    let original: Vec<_> = (1..=kept.len()).filter(|&j| kept[j - 1]).collect();
    post.latchs
        .retain(|l| kept[*l.input as usize - post.inputs.len() - 1]);
    let (mut model, remap) = post.coi_simplify();
    ensure!(
        !remap[first_bad.var()].is_none(),
        "first error simplified away"
    );
    let h = infer(&model, &original, first_bad.map_var(|v| remap[v]))?;
    log::debug!("{h:?}");
    let signal = |&j: &usize| -> Result<Lit> {
        let idx = original
            .binary_search(&j)
            .ok()
            .context("signal outside the property cone")?;
        Ok(model.latchs[idx].input.lit())
    };
    let tag = h.tag.iter().map(signal).collect::<Result<Vec<_>>>()?;
    let write = h.write.iter().map(signal).collect::<Result<Vec<_>>>()?;
    let occupied = signal(&h.occupied)?;
    let tag = model.new_ands_node(tag);
    let write = model.new_ands_node(write);
    let event = model.new_and_node(write, tag);
    model.bads = vec![model.new_and_node(event, !occupied)];
    Ok(Projection {
        event: h,
        model,
        original,
        prefix,
        steady,
    })
}

// Flatten only positive ANDs. Reject a candidate cube as soon as any
// remaining factor is an input, a constant or a complemented gate.
pub fn factors(a: &Aig, root: Lit) -> Vec<Lit> {
    let mut todo = vec![root];
    let mut result = vec![];
    let mut seen = GHashSet::default();
    while let Some(l) = todo.pop() {
        if !seen.insert(l) {
            continue;
        }
        let node = a.nodes[*l.var()];
        if l.polarity() && node.is_and() {
            todo.extend([node.fanin0(), node.fanin1()]);
        } else {
            result.push(l);
        }
    }
    result
}

impl Projection {
    /// Candidate state predicates, using signed original latch positions.
    /// The caller still has to prove both stages on the original relation.
    pub fn predicates(&self) -> [Vec<Vec<i32>>; 2] {
        let units = |facts: &[i32]| facts.iter().map(|&j| vec![j]).collect::<Vec<_>>();
        let mut steady = units(&self.steady);
        let e = &self.event;
        for &j in &e.fields {
            steady.push(vec![-(j as i32), e.occupied as i32]);
        }
        let mut write: Vec<_> = e.write.iter().chain(&e.tag).map(|&j| -(j as i32)).collect();
        write.push(e.occupied as i32);
        write.sort_unstable();
        steady.push(write);
        [units(&self.prefix), steady]
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clock_needs_equality_and_a_reset_phase() {
        let mut src = Aig::new();
        let clk = src.new_input().lit();
        let i = src.new_input().lit();
        let j = src.new_input().lit();
        let q = src.new_latch(Lit::FALSE, Some(Lit::FALSE)).lit();
        src.latchs[0].next = !q;
        src.new_latch(clk, Some(Lit::TRUE));
        let source = src.new_and_node(q, clk);
        let phase = src.new_eq_node(clk, q);
        let x = src.new_eq_node(i, source);
        let y = src.new_eq_node(j, source);
        src.constraints = vec![phase, x, y];
        let clock = detect_clock(&src).unwrap();
        assert_eq!(clock.phase, [-1, 2]);
        assert_eq!(clock.tied_inputs, [2, 3]);
        src.constraints[1] = !x;
        assert!(detect_clock(&src).is_err());
        src.constraints[1] = x;
        src.constraints[0] = !phase;
        assert!(detect_clock(&src).is_err());
        src.constraints[0] = phase;
        src.latchs[0].init = None;
        assert!(detect_clock(&src).is_err());
    }

    #[test]
    fn infers_write_from_a_failed_implication() {
        let mut src = Aig::new();
        let clear = src.new_input().lit();
        let data = src.new_input().lit();
        let select = src.new_input().lit();
        let a = src.new_latch(Lit::FALSE, None).lit();
        let b = src.new_latch(Lit::FALSE, None).lit();
        let x = src.new_latch(data, None).lit();
        let y = src.new_latch(select, None).lit();
        let write = src.new_and_node(x, y);
        let update = src.new_or_node(a, write);
        src.latchs[0].next = src.new_and_node(update, !clear);
        src.latchs[1].next = src.new_and_node(b, !clear);
        let bad = src.new_and_node(a, !b);
        src.bads.push(bad);
        let indices = [4, 7, 9, 12];
        let event = infer(&src, &indices, bad).unwrap();
        assert_eq!(event.occupied, 7);
        assert_eq!(event.fields, [4]);
        assert_eq!(event.tag, [12, 9]);
        assert!(event.write.is_empty());
        src.latchs[0].next = src.new_and_node(a, !clear);
        assert!(infer(&src, &indices, bad).is_err());
    }

    #[test]
    fn only_shared_guards_with_known_values_qualify() {
        let mut src = Aig::new();
        let i = src.new_input().lit();
        let q = src.new_latch(Lit::FALSE, None).lit();
        let update = src.new_and_node(i, !q);
        src.new_latch(update, None);
        src.new_latch(update, None);
        let keep = [true; 3];
        assert!(reset_guards(&src, &keep, &[None; 3]).is_empty());
        assert_eq!(
            reset_guards(&src, &keep, &[Some(Lit::FALSE), None, None]),
            [-1]
        );
        assert!(reset_guards(&src, &keep, &[Some(Lit::TRUE), None, None]).is_empty());
    }
}
