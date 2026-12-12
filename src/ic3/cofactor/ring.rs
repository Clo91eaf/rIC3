//! Synchronized one-hot controllers. SAT checks the cycle and the possible
//! idle self-loop. For each phase retain just constants and equalities among
//! data registers. The symbolic image may be wider than the reachable set.
use super::{Builder, functional, get};
use crate::{
    BlProof,
    ic3::IC3,
    transys::{Transys, TransysIf},
};
use giputils::hash::GHashMap;
use logicrs::{DagCnf, Lit, Var};

struct Ring {
    ready: Var,
    controls: Vec<Var>,
    data: Vec<Var>,
}

impl Ring {
    fn find(ts: &Transys) -> Option<Self> {
        let ready = ts
            .latch()
            .find(|&v| ts.init(v).is_some() && ts.next(v.lit()) == Lit::TRUE)?;
        let (controls, data): (Vec<_>, _) = ts
            .latch()
            .filter(|&v| v != ready)
            .partition(|&v| ts.init(v).is_some());
        let ring = Self {
            ready,
            controls,
            data,
        };
        if ring.controls.len() < 4
            || ring.controls.len() % 2 != 0
            || ring
                .mode(0)
                .iter()
                .any(|l| ts.init(l.var()) != Some(Lit::constant(l.polarity())))
        {
            return None;
        }
        Some(ring)
    }

    fn len(&self) -> usize {
        self.controls.len() / 2
    }

    fn mode(&self, k: usize) -> Vec<Lit> {
        let n = self.len();
        self.controls
            .iter()
            .enumerate()
            .map(|(i, v)| v.lit().not_if(i % n != n - 1 - k))
            .collect()
    }

    fn prove(&self, ts: &Transys, stop: impl Fn() -> bool) -> Option<BlProof> {
        if !functional(ts) || stop() {
            return None;
        }
        let n = self.len();
        let mut proof = ts.clone();
        let images: Vec<_> = (0..n)
            .map(|k| {
                let next: Vec<_> = self.mode(k).into_iter().map(|x| ts.next(x)).collect();
                proof.rel.new_and(next)
            })
            .collect();
        let mut sat = cadical::CaDiCaL::new();
        proof.load_trans(&mut sat, true);
        let gates: Vec<_> = ts
            .rel
            .iter()
            .skip(1)
            .filter_map(|(v, cs)| (!cs.is_empty()).then_some(v))
            .collect();
        let mut regions = vec![];
        let mut eqs: Vec<(Lit, Lit)> = vec![];
        for k in 0..n {
            if stop() {
                return None;
            }
            let mut mode = self.mode(k);
            if k > 0 {
                mode.push(self.ready.lit());
            }
            let mut hyp = mode.clone();
            hyp.push(!images[(k + 1) % n]);
            if k == 0 {
                hyp.push(!images[0]);
            }
            if sat.solve_limited(&hyp, 2000) != Some(false) {
                return None;
            }

            // Fresh symbols discard correlations other than the explicitly
            // recorded register equalities. Do not constrain the idle data.
            let mut out = DagCnf::new();
            let mut map = vec![Lit::FALSE; ts.rel.num_var()];
            for v in ts.latch().chain(ts.input()) {
                map[usize::from(v)] = out.new_var().lit();
            }
            for &l in &mode {
                map[usize::from(l.var())] = Lit::constant(l.polarity());
            }
            for (x, y) in eqs.drain(..) {
                map[usize::from(x.var())] = get(&map, y);
                mode.push(proof.rel.new_xnor(x, y));
            }
            regions.push(proof.rel.new_and(mode));
            Builder::default().eval(&ts.rel, &mut out, &mut map, &gates)?;
            if get(&map, ts.bad[0]) != Lit::FALSE {
                return None;
            }
            if k + 1 == n {
                break;
            }
            let mut seen: GHashMap<Var, Lit> = GHashMap::default();
            for &v in &self.data {
                let x = v.lit();
                let expr = get(&map, ts.next(x));
                if expr.var().is_constant() {
                    eqs.push((x, expr));
                } else if let Some(&y) = seen.get(&expr.var()) {
                    eqs.push((x, y.not_if(!expr.polarity())));
                } else {
                    seen.insert(expr.var(), x.not_if(!expr.polarity()));
                }
            }
        }
        let invariant = proof.rel.new_or(regions);
        proof.bad[0] = proof.rel.new_or([ts.bad[0], !invariant]);
        Some(BlProof::new(proof))
    }
}

impl IC3 {
    pub(crate) fn ring_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || ts.bad.len() != 1
            || !ts.constraint.is_empty()
            || !(5..=33).contains(&ts.init.len())
            || ts.init.len() * 4 > ts.latch.len()
            || ts.rel.num_var() > 32768
            || self.is_interrupted()
        {
            return None;
        }
        Ring::find(ts)?.prove(ts, || self.is_interrupted())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transys::unroll::TransysUnroll;

    #[test]
    fn synchronized_registers_and_broken_phases() {
        let mut ts = Transys::new();
        let r = ts.new_var();
        ts.add_latch(r, Some(Lit::FALSE), Lit::TRUE);
        let input = ts.new_var();
        ts.add_input(input);
        let mut starts = vec![];
        for _ in 0..2 {
            let done = ts.new_var();
            let start = ts.new_var();
            ts.add_latch(done, Some(Lit::FALSE), start.lit());
            ts.add_latch(start, Some(Lit::TRUE), done.lit());
            starts.push(start);
        }
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(x, None, input.lit());
        ts.add_latch(y, None, !input.lit());
        let equal = ts.rel.new_xnor(x.lit(), y.lit());
        ts.bad.push(ts.rel.new_and([!starts[0].lit(), equal]));
        let ring = Ring::find(&ts).unwrap();
        let proof = ring.prove(&ts, || false).unwrap();
        let mut u = TransysUnroll::new(&proof.proof);
        u.unroll();
        let mut s = cadical::CaDiCaL::new();
        u.load_trans(&mut s, 0, true);
        u.load_trans(&mut s, 1, true);
        let bad = proof.bad[0];
        assert_eq!(
            s.solve_limited(&[!bad, u.lit_next(bad, 1)], 500),
            Some(false)
        );
        assert!(ring.prove(&ts, || true).is_none());
        let mut broken = ts.clone();
        broken.next.insert(starts[1], Lit::TRUE);
        assert!(ring.prove(&broken, || false).is_none());
        ts.next.insert(y, input.lit());
        assert!(ring.prove(&ts, || false).is_none());
    }
}
