//! Evaluate up to 64 queued states with all inputs unknown. A register
//! value can settle a gate even if some of its inputs are still unknown.
//! Only concrete replay can validate a trace proposed by this search.
use super::{Node, Prop, idx};
use crate::{
    ic3::sim::{Gate, evaluate},
    transys::{Transys, TransysIf},
};
use logicrs::Var;
use std::ops::{BitOrAssign, Not, Range};

// A lane in neither mask is unknown. The empty disjunction used by
// evaluate starts false, so Default sets every bit of the false mask.
#[derive(Clone, Copy)]
struct Lanes {
    yes: u64,
    no: u64,
}

impl Default for Lanes {
    fn default() -> Self {
        Self { yes: 0, no: !0 }
    }
}

impl Not for Lanes {
    type Output = Self;
    fn not(self) -> Self {
        Self {
            yes: self.no,
            no: self.yes,
        }
    }
}

impl BitOrAssign for Lanes {
    fn bitor_assign(&mut self, b: Self) {
        self.yes |= b.yes;
        self.no &= b.no;
    }
}

pub(super) struct Batch<'a> {
    gates: Vec<Gate<'a>>,
    outputs: Vec<Var>,
    bits: Vec<Lanes>,
    seeds: Vec<(Var, Lanes)>,
    active: Range<usize>,
}

impl<'a> Batch<'a> {
    pub(super) fn new(ts: &'a Transys) -> Self {
        let mut bits = vec![Lanes { yes: 0, no: 0 }; ts.rel.num_var()];
        bits[usize::from(Var::CONST)] = Lanes::default();
        let mut mixed = vec![false; bits.len()];
        let mut output = vec![false; bits.len()];
        let mut gates = vec![];
        for v in ts.input() {
            mixed[usize::from(v)] = true;
        }
        for (v, clauses) in ts.rel.iter().skip(1) {
            let deps = ts.rel.dep(v);
            // Retain the state-only boundary and the gates downstream of it.
            // Interior state-only logic need not be copied into each scalar query.
            if deps.iter().any(|&d| mixed[usize::from(d)]) {
                mixed[usize::from(v)] = true;
                output[usize::from(v)] = true;
                for &d in deps {
                    if !mixed[usize::from(d)] && !ts.rel.is_leaf(d) {
                        output[usize::from(d)] = true;
                    }
                }
            }
            for c in clauses {
                if let Some((&z, args)) = c.as_slice().split_last()
                    && z.polarity()
                {
                    gates.push((v, args));
                }
            }
        }
        Self {
            gates,
            bits,
            outputs: ts
                .rel
                .var_iter_woc()
                .filter(|&v| output[usize::from(v)])
                .collect(),
            seeds: vec![],
            active: 0..0,
        }
    }

    pub(super) fn seed(&mut self, p: &mut Prop<'_>, nodes: &[Node], parent: usize) {
        if !self.active.contains(&parent) {
            self.active = parent..(parent + 64).min(nodes.len());
            if self.active.len() < 4 {
                self.active = 0..0;
                return;
            }
            for v in p.ts.latch() {
                self.bits[usize::from(v)] = Lanes::default();
            }
            for (lane, node) in nodes[self.active.clone()].iter().enumerate() {
                for &l in node.state.iter() {
                    if l.polarity() {
                        let v = &mut self.bits[idx(l)];
                        v.yes |= 1 << lane;
                        v.no &= !(1 << lane);
                    }
                }
            }

            evaluate(&self.gates, &mut self.bits);
            // Do not scan gates that were unresolved for the whole batch
            // every time another state reaches the front of the queue.
            self.seeds.clear();
            for &v in &self.outputs {
                let x = self.bits[usize::from(v)];
                if x.yes | x.no != 0 {
                    self.seeds.push((v, x));
                }
            }
        }
        let lane = 1u64 << (parent - self.active.start);
        for &(v, b) in &self.seeds {
            if (b.yes | b.no) & lane != 0 {
                p.set(v.lit().not_if(b.yes & lane == 0));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::{Lit, LitVec};

    #[test]
    fn mixed_gates_only_seed_values_independent_of_free_inputs() {
        let mut ts = Transys::new();
        let [a, b] = std::array::from_fn(|_| {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            v.lit()
        });
        let [x, y] = std::array::from_fn(|_| {
            let v = ts.new_var();
            ts.add_input(v);
            v.lit()
        });
        let left = ts.rel.new_and([a, !x]);
        let right = ts.rel.new_or([b, y]);
        let parity = ts.rel.new_xor(left, right);
        let nodes: Vec<_> = (0..132)
            .map(|i| Node {
                state: LitVec::from_iter([a.not_if(i & 1 == 0), b.not_if(i & 2 == 0)]),
                parent: 0,
                input: LitVec::new(),
            })
            .collect();
        let mut batch = Batch::new(&ts);
        let mut p = Prop::new(&ts);
        for (i, node) in nodes.iter().enumerate() {
            p.reset();
            for &l in node.state.iter() {
                p.set(l);
            }
            batch.seed(&mut p, &nodes, i);
            assert_eq!(p.get(left), if i & 1 == 0 { -1 } else { 0 });
            assert_eq!(p.get(right), if i & 2 != 0 { 1 } else { 0 });
            assert_eq!(p.get(parity), if i & 3 == 2 { 1 } else { 0 });
            let start = p.changed.len();
            for input in 0..4 {
                p.rewind(start, &[]);
                p.set(x.not_if(input & 1 == 0));
                p.set(y.not_if(input & 2 == 0));
                let expected = (i & 1 != 0 && input & 1 == 0) ^ (i & 2 != 0 || input & 2 != 0);
                assert_eq!(p.eval(parity, 0), if expected { 1 } else { -1 });
            }
        }
    }

    #[test]
    fn seed_matches_scalar_evaluation_for_every_lane_and_short_tail() {
        let mut ts = Transys::new();
        let u = ts.new_var();
        ts.add_input(u);
        let mut vars = vec![];
        for _ in 0..7 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
            vars.push(v);
        }
        let parity = vars
            .iter()
            .fold(Lit::FALSE, |p, v| ts.rel.new_xor(p, v.lit()));
        let total = ts.rel.new_xor(parity, u.lit());
        let nodes = (0..130usize)
            .map(|n| Node {
                state: vars
                    .iter()
                    .enumerate()
                    .map(|(j, v)| v.lit().not_if(n >> j & 1 == 0))
                    .collect(),
                parent: 0,
                input: LitVec::new(),
            })
            .collect::<Vec<_>>();
        let mut batch = Batch::new(&ts);
        let mut p = Prop::new(&ts);
        for (i, node) in nodes.iter().enumerate() {
            p.reset();
            for &l in node.state.iter() {
                p.set(l);
            }
            batch.seed(&mut p, &nodes, i);
            let positive = (i & 127).count_ones() % 2 == 1;
            if i < 128 {
                assert_eq!(p.get(parity) > 0, positive);
            }
            assert_eq!(p.get(total), 0);
            p.set(u.lit());
            assert_eq!(p.eval(total, 0), if positive { -1 } else { 1 });
        }
    }
}
