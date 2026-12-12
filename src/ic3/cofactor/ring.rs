//! Synchronized one-hot controllers. SAT checks the cycle and the possible
//! idle self-loop. Use sampled history on long cycles, or constants and
//! equalities among data registers when a shorter proof is available.
mod history;
use super::{Builder, functional, get};
use crate::{
    BlProof,
    ic3::IC3,
    transys::{Transys, TransysIf},
};
use giputils::hash::GHashMap;
use logicrs::{DagCnf, Lit, Var, satif::Satif};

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
        }
        let phases = self.phases(ts, &gates, &stop)?;
        self.aliases(ts, &phases, &stop).or_else(|| {
            if n > 16 && !stop() {
                self.history(ts, &phases, &stop)
            } else {
                None
            }
        })
    }

    fn aliases(
        &self,
        ts: &Transys,
        phases: &[history::Phase],
        stop: &impl Fn() -> bool,
    ) -> Option<BlProof> {
        let n = self.len();
        let mut proof = ts.clone();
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
            phases[k].eval(ts, &mut Builder::default(), &mut out, &mut map)?;
            if get(&map, ts.bad[0]) != Lit::FALSE {
                return None;
            }
            if k + 1 == n {
                break;
            }
            let mut seen: GHashMap<Var, Lit> = GHashMap::default();
            let live = &phases[k + 1].state;
            let mut values: Vec<_> = live.iter().map(|&v| get(&map, ts.next(v.lit()))).collect();
            if n > 16 {
                refine(&out, &mut values, stop)?;
            }
            for (&v, expr) in live.iter().zip(values) {
                let x = v.lit();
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

// Substitution alone misses registers computed by different gates.
// Compare only likely matches, using the joint fan-in of the two images.
// The solver sees no assumptions about the inputs or free state bits.
fn equivalent(out: &DagCnf, a: Lit, b: Lit) -> bool {
    let mut solver = cadical::CaDiCaL::new();
    let mut map = GHashMap::default();
    map.insert(Var::CONST, solver.new_var().lit());
    solver.add_clause(&[Lit::TRUE]);
    let mut todo = vec![a.var(), b.var()];
    let mut nodes = vec![];
    while let Some(v) = todo.pop() {
        if map.contains_key(&v) {
            continue;
        }
        if nodes.len() >= 8192 {
            return false;
        }
        map.insert(v, solver.new_var().lit());
        todo.extend_from_slice(out.dep(v));
        nodes.push(v);
    }
    let remap = |x: Lit| map[&x.var()].not_if(!x.polarity());
    for v in nodes {
        for c in &out[v] {
            solver.add_clause(&c.iter().copied().map(remap).collect::<Vec<_>>());
        }
    }
    let (x, y) = (remap(a), remap(b));
    solver.solve_limited(&[x, !y], 120) == Some(false)
        && solver.solve_limited(&[!x, y], 120) == Some(false)
}

fn refine(out: &DagCnf, images: &mut [Lit], stop: &impl Fn() -> bool) -> Option<()> {
    use rand::{RngExt, SeedableRng, rngs::SmallRng};
    let mut rng = SmallRng::seed_from_u64(347);
    let mut values = vec![[0u64; 8]; out.num_var()];
    for (v, cs) in out.iter().skip(1) {
        let mut bits = [0u64; 8];
        if cs.is_empty() {
            bits = rng.random();
        }
        for c in cs {
            let (&l, args) = c.as_slice().split_last()?;
            if l.polarity() {
                let mut mask = [u64::MAX; 8];
                for &x in args {
                    for (b, y) in mask.iter_mut().zip(values[usize::from(x.var())]) {
                        *b &= if x.polarity() { !y } else { y };
                    }
                }
                for (b, y) in bits.iter_mut().zip(mask) {
                    *b |= y;
                }
            }
        }
        values[usize::from(v)] = bits;
    }
    let mut cand = GHashMap::default();
    let mut cache = GHashMap::default();
    let mut calls = 0;
    // A constant signature can attract many unrelated, rarely enabled gates.
    let mut flat = 0;
    for x in images {
        let bits = values[usize::from(x.var())].map(|a| if x.polarity() { a } else { !a });
        let y = *cand.entry(bits).or_insert(*x);
        if y == *x {
            continue;
        }
        if stop() {
            return None;
        }
        let same = cache.entry(*x).or_insert_with(|| {
            if bits == [0; 8] || bits == [!0; 8] {
                flat += 1;
                if flat > 6 {
                    return false;
                }
            }
            calls += 1;
            calls <= 256 && equivalent(out, *x, y)
        });
        if *same {
            *x = y;
        }
    }
    Some(())
}

impl IC3 {
    pub(crate) fn ring_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || ts.bad.len() != 1
            || !ts.constraint.is_empty()
            || !(5..=97).contains(&ts.init.len())
            || ts.init.len() * 4 > ts.latch.len()
            || ts.rel.num_var() > 65536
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
    fn compare_images_on_their_combined_fanins() {
        let mut out = DagCnf::new();
        let a = out.new_var().lit();
        let b = out.new_var().lit();
        let c = out.new_var().lit();
        let bc = out.new_or([b, c]);
        let left = out.new_and([a, bc]);
        let ab = out.new_and([a, b]);
        let ac = out.new_and([a, c]);
        let right = out.new_or([ab, ac]);
        assert!(equivalent(&out, left, right));
        assert!(!equivalent(&out, left, ab));
        assert!(!equivalent(&out, ab, left));
        let mut images = [left, right, ab];
        refine(&out, &mut images, &|| false).unwrap();
        assert_eq!(images, [left, left, ab]);
        assert!(refine(&out, &mut [left, right], &|| true).is_none());
    }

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
