//! Adjacent entries in the breadth-first queue are complete register
//! assignments. Evaluate logic independent of the next input once for
//! the whole batch, then only seed the gates used by input-dependent logic.
use super::{Node, Prop, idx};
use crate::{
    ic3::sim::{Gate, evaluate},
    transys::{Transys, TransysIf},
};
use logicrs::Var;
use std::ops::Range;

pub(super) struct Batch<'a> {
    gates: Vec<Gate<'a>>,
    outputs: Vec<Var>,
    bits: Vec<u64>,
    active: Range<usize>,
}

impl<'a> Batch<'a> {
    pub(super) fn new(ts: &'a Transys) -> Self {
        let mut mixed = vec![false; ts.rel.num_var()];
        let mut boundary = vec![false; mixed.len()];
        let mut gates = vec![];
        for v in ts.input() {
            mixed[usize::from(v)] = true;
        }
        for (v, clauses) in ts.rel.iter().skip(1) {
            let deps = ts.rel.dep(v);
            if deps.iter().any(|&d| mixed[usize::from(d)]) {
                mixed[usize::from(v)] = true;
                for &d in deps {
                    if !mixed[usize::from(d)] && !ts.rel.is_leaf(d) {
                        boundary[usize::from(d)] = true;
                    }
                }
            } else {
                for c in clauses {
                    if let Some((&z, args)) = c.as_slice().split_last()
                        && z.polarity()
                    {
                        gates.push((v, args));
                    }
                }
            }
        }
        Self {
            gates,
            outputs: ts
                .rel
                .var_iter_woc()
                .filter(|&v| boundary[usize::from(v)])
                .collect(),
            bits: vec![0; mixed.len()],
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
                self.bits[usize::from(v)] = 0;
            }
            for (lane, node) in nodes[self.active.clone()].iter().enumerate() {
                for &l in node.state.iter() {
                    self.bits[idx(l)] |= u64::from(l.polarity()) << lane;
                }
            }
            evaluate(&self.gates, &mut self.bits);
        }
        let lane = 1u64 << (parent - self.active.start);
        for &v in &self.outputs {
            p.set(v.lit().not_if(self.bits[usize::from(v)] & lane == 0));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::{Lit, LitVec};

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
