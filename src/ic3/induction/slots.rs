//! Project ordered transaction slots onto a common control automaton.
//! The proposed order, count and position are all untrusted. Check the
//! strengthened property by induction on the original transition relation.
mod recognize;
use super::Evidence;
use crate::transys::{Transys, TransysIf, project::project, unroll::TransysUnroll};
use aig::Aig;
use cadical::CaDiCaL;
use logicrs::{Lit, LitVec, LitVvec, satif::Satif};
use recognize::Layout;

struct Slot {
    active: Lit,
    sent: Lit,
    received: Lit,
    done: Lit,
    delivered: Lit,
    live: Lit,
    cursor: Lit,
    older: Vec<Lit>,
}

// sum[k] holds when the active slots owe k responses. Each slot may
// issue up to two requests, and cannot receive more than it issued.
fn seed(model: &Aig, layout: &Layout) -> Aig {
    let mut a = Aig::new();
    let inputs: Vec<_> = model.latchs.iter().map(|_| a.new_input().lit()).collect();
    let r = |i: usize| inputs[i - 1];
    let mut clauses = vec![];
    for (x, reg) in inputs.iter().zip(&model.latchs) {
        if reg.next.var().is_constant() && Some(reg.next) == reg.init {
            clauses.push(x.not_if(reg.next == Lit::FALSE));
        }
    }
    let mut sum = vec![Lit::TRUE];
    let mut slots = vec![];
    for row in &layout.rows {
        let active = r(row.active);
        let [hi, lo] = row.sent.map(r);
        let [u, v] = row.received.map(r);
        for rule in [
            a.new_or_node(!hi, !lo),
            a.new_or_node(!u, !v),
            a.new_imply_node(u, hi),
            a.new_ors_node([!v, hi, lo]),
        ] {
            clauses.push(a.new_imply_node(active, rule));
        }
        let first = a.new_and_node(lo, !v);
        let second = a.new_and_node(hi, v);
        let one = a.new_or_node(first, second);
        let one = a.new_and_node(active, one);
        let two = a.new_ands_node([active, hi, !u, !v]);
        let zero = a.new_and_node(!one, !two);
        let mut next = vec![Lit::FALSE; sum.len() + 2];
        for (k, &prev) in sum.iter().enumerate() {
            for (delta, condition) in [zero, one, two].into_iter().enumerate() {
                let term = a.new_and_node(prev, condition);
                next[k + delta] = a.new_or_node(next[k + delta], term);
            }
        }
        sum = next;
        slots.push(Slot {
            active,
            sent: a.new_or_node(hi, lo),
            received: a.new_or_node(u, v),
            done: a.new_and_node(r(row.done), !r(row.pending)),
            delivered: zero,
            live: a.new_ands_node([active, !r(row.dropped), !r(row.consumed)]),
            cursor: r(row.cursor),
            older: row.older.iter().copied().map(r).collect(),
        });
    }
    let mut counts = vec![];
    for (k, pred) in sum.into_iter().enumerate() {
        let bits = layout
            .count
            .iter()
            .enumerate()
            .map(|(j, &bit)| r(bit).not_if(k.checked_shr(j as u32).unwrap_or(0) & 1 == 0));
        counts.push(a.new_ands_node(bits.chain([pred])));
    }
    clauses.push(a.new_ors_node(counts));

    let guard = r(layout.guard);
    let position = !a.new_eq_node(r(layout.offset), r(layout.carry));
    clauses.push(a.new_ors_node([!guard, !r(layout.carry), r(layout.half)]));
    let empty = a.new_ands_node(slots.iter().map(|s| !s.live));
    let start = a.new_and_node(empty, position);
    let aligned = a.new_eq_node(start, r(layout.empty_cursor));
    clauses.push(a.new_imply_node(guard, aligned));
    for (i, s) in slots.iter().enumerate() {
        clauses.push(a.new_or_node(!s.active, !s.older[i]));
        let mut head = position;
        for (j, t) in slots.iter().enumerate() {
            if i == j {
                continue;
            }
            let older = s.older[j];
            let waiting = a.new_and_node(t.live, older);
            head = a.new_and_node(head, !waiting);
            // Age bits induce a strict total order on active slots.
            clauses.push(a.new_ors_node([!s.active, !older, t.active]));
            if i < j {
                let eq = a.new_eq_node(older, t.older[i]);
                clauses.push(a.new_ors_node([!s.active, !t.active, !eq]));
            }
            for (k, &earlier) in t.older.iter().enumerate() {
                if k != i && k != j {
                    clauses.push(a.new_ors_node([!s.active, !older, !earlier, s.older[k]]));
                }
            }
            // Requests and responses both respect that order.
            clauses.push(a.new_ors_node([!s.active, !older, !s.sent, t.done]));
            clauses.push(a.new_ors_node([!s.active, !older, !s.received, t.delivered]));
        }
        let aligned = a.new_eq_node(s.cursor, head);
        clauses.push(a.new_ors_node([!guard, !s.live, aligned]));
    }
    let root = a.new_ands_node(clauses);
    a.outputs.push(root);
    a
}

fn extend(ts: &mut Transys, inv: &Aig) -> Lit {
    let mut map = vec![Lit::FALSE; inv.nodes.len()];
    for (&v, &x) in inv.inputs.iter().zip(&ts.latch) {
        map[usize::from(v)] = x.lit();
    }
    let lookup = |m: &[Lit], x: Lit| m[usize::from(x.var())].not_if(!x.polarity());
    for (i, node) in inv.nodes.iter().enumerate().filter(|(_, g)| g.is_and()) {
        map[i] = ts
            .rel
            .new_and([lookup(&map, node.fanin0), lookup(&map, node.fanin1)]);
    }
    lookup(&map, inv.outputs[0])
}

const DEPTH: usize = 3;

// Validate the candidate from scratch. At each base depth load only the
// constraints up to that frame. Never require a bad prefix to be extendible.
fn validate(ts: &Transys, inv: Lit, stop: &impl Fn() -> bool) -> Option<()> {
    let mut u = TransysUnroll::new(ts);
    let mut s = CaDiCaL::new();
    s.new_var();
    s.add_clause(&[Lit::TRUE]);
    let mut init = vec![];
    for v in ts.latch() {
        if let Some(x) = ts.init(v) {
            init.push(v.lit().not_if(!x.try_constant()?));
        }
    }
    for t in 0..=DEPTH {
        if stop() {
            return None;
        }
        u.unroll_to(t);
        u.load_trans(&mut s, t, true);
        let state = u.lit_next(inv, t);
        let bad = u.lit_next(ts.bad[0], t);
        // Prove one-step closure without assuming safety, then use it
        // for the base cases and for the unrestricted three-step suffix.
        if t == 0 {
            init.push(!state);
            if s.solve_limited(&init, 50_000)? {
                return None;
            }
            init.pop();
        }
        if t == 1 && s.solve_limited(&[!state], 150_000)? {
            return None;
        }
        if t == DEPTH {
            if s.solve_limited(&[bad], 150_000)? {
                return None;
            }
        } else {
            s.add_clause(&[state]);
            init.push(bad);
            if s.solve_limited(&init, 50_000)? {
                return None;
            }
            init.pop();
        }
    }
    Some(())
}

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<Evidence> {
    if ts.bad.len() != 1
        || ts.constraint.is_empty()
        || ts.input.len() < 2
        || !(32..=4096).contains(&ts.latch.len())
        || ts.rel.num_var() > 65_536
        || stop()
    {
        return None;
    }
    let model = Aig::from(ts);
    let layout = recognize::recognize(&model)?;
    let groups: Vec<_> = layout.rows.iter().map(|r| r.group.clone()).collect();
    let seed = seed(&model, &layout);
    log::debug!(
        "projecting {} transaction slots with {} local bits",
        groups.len(),
        groups[0].len() - 1
    );
    let candidate = project(&model, &seed, &groups, &|_| stop())
        .map_err(|err| log::debug!("slot projection: {err}"))
        .ok()?;
    let mut ext = ts.clone();
    let inv = extend(&mut ext, &candidate);
    validate(&ext, inv, &stop)?;
    log::info!(
        "IC3 proved an ordered pool of {} transaction slots by {DEPTH}-step induction",
        groups.len()
    );
    Some(Evidence::Induction {
        depth: DEPTH,
        cubes: LitVvec::from_iter([LitVec::from(!inv)]),
        extended: Some(Box::new(ext)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::Lbool;

    #[test]
    fn rejects_a_false_seed_and_a_non_inductive_seed() {
        let mut ts = Transys::new();
        let v = ts.new_var();
        ts.add_latch(v, Some(Lit::FALSE), Lit::TRUE);
        ts.bad.push(Lit::FALSE);
        for inv in [v.lit(), !v.lit()] {
            assert!(validate(&ts, inv, &|| false).is_none());
        }
        assert!(validate(&ts, Lit::TRUE, &|| false).is_some());
        assert!(validate(&ts, Lit::TRUE, &|| true).is_none());
    }

    #[test]
    fn catches_short_dead_end_and_failure_at_induction_depth() {
        for depth in 0..=DEPTH {
            let mut ts = Transys::new();
            let mut bad = Lit::TRUE;
            for _ in 0..depth {
                let v = ts.new_var();
                ts.add_latch(v, Some(Lit::FALSE), bad);
                bad = v.lit();
            }
            let end = ts.new_var();
            ts.add_latch(end, Some(Lit::FALSE), bad);
            ts.constraint.push(!end.lit());
            ts.bad.push(bad);
            assert!(validate(&ts, Lit::TRUE, &|| false).is_none());
        }
    }

    #[test]
    fn one_active_slot_counts_responses_and_ignores_inactive_data() {
        let mut model = Aig::new();
        for _ in 0..18 {
            model.new_latch(Lit::FALSE, None);
        }
        let layout = Layout {
            rows: vec![recognize::Row {
                active: 1,
                sent: [2, 3],
                received: [4, 5],
                done: 6,
                pending: 7,
                dropped: 8,
                consumed: 9,
                cursor: 10,
                older: vec![11],
                group: vec![],
            }],
            count: vec![12, 13],
            empty_cursor: 14,
            guard: 15,
            offset: 16,
            carry: 17,
            half: 18,
        };
        let a = seed(&model, &layout);
        let root = a.outputs[0];
        for active in [false, true] {
            for sent in 0usize..4 {
                for received in 0usize..4 {
                    for count in 0usize..4 {
                        let mut bits = vec![Lbool::FALSE; 18];
                        for (i, b) in [
                            (1, active),
                            (2, sent > 1),
                            (3, sent % 2 == 1),
                            (4, received > 1),
                            (5, received % 2 == 1),
                            (12, count % 2 == 1),
                            (13, count > 1),
                        ] {
                            if b {
                                bits[i - 1] = Lbool::TRUE;
                            }
                        }
                        let values = a.ternary_simulate(&bits, &[]);
                        let ok = values[*root.var()].not_if(!root.polarity()) == Lbool::TRUE;
                        let expected = if active {
                            sent <= 2 && received + count == sent
                        } else {
                            count == 0
                        };
                        assert_eq!(ok, expected, "{active} {sent} {received} {count}");
                    }
                }
            }
        }
    }
}
