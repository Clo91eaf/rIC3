//! Guarded register correspondence after a two-stage reset.
//!
//! We look for latches r' = 1, g' = r, initially false. Simulation proposes
//! E, a set of latch equalities after g becomes true. SAT checks the original
//! safety property in all three phases and proves E on entry to the last
//! phase. When g & E does not imply E', cover the offending states with
//! cubes C. A separate IC3 proof of !(g & C) on the unmodified transition
//! relation closes the induction. For many pairs we instead learn cubes
//! disjoint from the entry image and check their closure alongside E.
//! Failure of any subgoal is inconclusive.

mod closure;
mod window;
use super::{
    IC3, IC3Config,
    sim::{Simulation, evaluate, read},
};
use crate::{
    BlProof, Engine, McResult,
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use logicrs::{Lit, satif::Satif};
use rand::{RngExt, SeedableRng, rngs::SmallRng};
use std::collections::HashMap;

struct Reset {
    ready: Lit,
    guard: Lit,
    pairs: Vec<(Lit, Lit)>,
}

impl Reset {
    fn propose(ts: &Transys) -> Option<Self> {
        let (guard, ready) = ts.latch().find_map(|v| {
            let r = ts.next(v.lit());
            (ts.init(v) == Some(Lit::FALSE)
                && r.polarity()
                && ts.latch.contains(&r.var())
                && ts.init(r.var()) == Some(Lit::FALSE)
                && ts.next(r) == Lit::TRUE)
                .then_some((v.lit(), r))
        })?;
        let mut gates = vec![];
        for (v, cs) in ts.rel.iter().skip(1) {
            for c in cs {
                let (&out, args) = c.as_slice().split_last()?;
                if out.var() != v || args.iter().any(|x| x.var() >= v) {
                    return None;
                }
                if out.polarity() {
                    gates.push((v, args));
                }
            }
        }
        let mut rng = SmallRng::seed_from_u64(147);
        let mut values = vec![0u64; ts.rel.num_var()];
        let mut state: Vec<_> = ts
            .latch()
            .map(|v| {
                ts.init(v)
                    .and_then(|x| x.try_constant())
                    .map(|x| if x { u64::MAX } else { 0 })
            })
            .collect::<Option<_>>()?;
        let mut samples = vec![vec![]; ts.latch.len()];
        for k in 0..24 {
            for v in ts.input() {
                values[usize::from(v)] = rng.random();
            }
            for ((v, &x), sig) in ts.latch().zip(&state).zip(&mut samples) {
                values[usize::from(v)] = x;
                if k >= 2 {
                    sig.push(x);
                }
            }
            evaluate(&gates, &mut values);
            for (v, x) in ts.latch().zip(&mut state) {
                *x = read(&values, ts.next(v.lit()));
            }
        }
        let mut seen = HashMap::new();
        let mut pairs = vec![];
        for (v, sig) in ts.latch().zip(samples) {
            let x = v.lit();
            if x != guard && x != ready {
                let y = *seen.entry(sig).or_insert(x);
                if x != y {
                    pairs.push((x, y));
                }
            }
        }
        Some(Self {
            ready,
            guard,
            pairs,
        })
    }

    fn project(&self, ts: &Transys, stop: impl Fn() -> bool) -> Option<Vec<Vec<Lit>>> {
        let mut s = CaDiCaL::new();
        ts.load_trans(&mut s, true);
        if s.solve_limited(&[!self.ready, !self.guard, ts.bad[0]], 2000) != Some(false) {
            return None;
        }
        let mut needed = vec![false; ts.rel.num_var()];
        needed[usize::from(ts.bad[0].var())] = true;
        for &(x, y) in &self.pairs {
            for p in [x, y] {
                needed[usize::from(ts.next(p).var())] = true;
            }
        }
        let vars: Vec<_> = ts.rel.var_iter_woc().collect();
        for &v in vars.iter().rev() {
            if needed[usize::from(v)] {
                for &d in ts.rel.dep(v) {
                    needed[usize::from(d)] = true;
                }
            }
        }
        let simulation = Simulation::new(ts);
        let mut cubes = vec![];
        for active in [true, false] {
            let mut phase = Phase::new(ts, self, active, CaDiCaL::without_inprocessing());
            phase.sweep(ts, Some(&needed), &stop)?;
            let bad = phase.map(ts.bad[0]);
            if phase.sat.solve_limited(&[bad], 12000) != Some(false) {
                return None;
            }
            for &(x, y) in &self.pairs {
                let (a, b) = (phase.map(ts.next(x)), phase.map(ts.next(y)));
                if a == b {
                    continue;
                }
                for mismatch in [[a, !b], [!a, b]] {
                    loop {
                        if stop() {
                            return None;
                        }
                        if !phase.sat.solve_limited(&mismatch, 2000)? {
                            break;
                        }
                        // No assumption of correspondence on entry. Cubes
                        // learned in the active phase do not constrain it.
                        if !active || cubes.len() >= 256 {
                            return None;
                        }
                        let cube = phase.lift(ts, &mismatch, Some((&simulation, &cubes)))?;
                        if cube.is_empty() || cube.len() > 64 {
                            return None;
                        }
                        phase
                            .sat
                            .add_clause(&cube.iter().map(|&x| !x).collect::<Vec<_>>());
                        cubes.push(cube);
                    }
                }
            }
        }
        // Shorter cubes found later can cover several earlier models.
        cubes.sort_by_key(Vec::len);
        let mut cover: Vec<Vec<Lit>> = vec![];
        for c in cubes {
            if !cover.iter().any(|d| d.iter().all(|l| c.contains(l))) {
                cover.push(c);
            }
        }
        Some(cover)
    }
}

impl IC3 {
    pub(super) fn reset_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !ts.constraint.is_empty()
            || ts.bad.len() != 1
            || !(128..=4096).contains(&ts.latch.len())
            || ts.latch.len() != ts.init.len()
            || ts.input.len() < ts.latch.len()
            || ts.rel.num_var() > 65536
            || self.is_interrupted()
        {
            return None;
        }
        let mut reset = Reset::propose(ts)?;
        if !(16..=2048).contains(&reset.pairs.len()) {
            return None;
        }
        let direct = reset.pairs.len() > 512;
        let cubes = if direct {
            reset.close(ts, || self.is_interrupted())?
        } else {
            reset.project(ts, || self.is_interrupted())?
        };
        let exceptions = cubes.len();
        let mut proof = ts.clone();
        let original = ts.bad[0];
        if !cubes.is_empty() {
            let terms: Vec<_> = cubes.into_iter().map(|c| proof.rel.new_and(c)).collect();
            let forbidden = proof.rel.new_or(terms);
            proof.bad[0] = proof.rel.new_and([reset.guard, forbidden]);
            if !direct {
                let mut cfg = IC3Config::default();
                cfg.adaptive = false;
                cfg.preproc.scorr = false;
                cfg.preproc.frts = false;
                cfg.time_limit = Some(self.cfg.time_limit.map_or(20, |n| {
                    n.saturating_sub(self.statistic.time.time().as_secs())
                        .min(20)
                }));
                let mut sub = IC3::new(cfg, proof, Default::default());
                sub.ctrl = self.ctrl.clone();
                if sub.check()[0] != McResult::UNSAT || self.is_interrupted() {
                    return None;
                }
                proof = sub.proof().proof;
            }
        }
        let mut violations = vec![!reset.ready];
        for (x, y) in reset.pairs {
            violations.push(proof.rel.new_xor(x, y));
        }
        let violation = proof.rel.new_or(violations);
        let mismatch = proof.rel.new_and([reset.guard, violation]);
        proof.bad[0] = proof.rel.new_or([original, proof.bad[0], mismatch]);
        if self.tracer.need_cert() {
            let method = if direct { "closure" } else { "projection" };
            log::info!("IC3 proved reset {method} with {exceptions} exceptions");
        }
        Some(BlProof::new(proof))
    }
}

struct Phase {
    sat: CaDiCaL,
    repr: Vec<Lit>,
}

impl Phase {
    fn new(ts: &Transys, reset: &Reset, active: bool, mut sat: CaDiCaL) -> Self {
        sat.new_var_to(ts.max_var());
        sat.add_clause(&[Lit::TRUE]);
        let mut repr: Vec<_> = ts.rel.var_iter().map(|v| v.lit()).collect();
        if active {
            for &(a, b) in &reset.pairs {
                repr[usize::from(a.var())] = b;
            }
        }
        repr[usize::from(reset.guard.var())] = Lit::constant(active);
        repr[usize::from(reset.ready.var())] = Lit::TRUE;
        Self { sat, repr }
    }
    fn map(&self, x: Lit) -> Lit {
        self.repr[usize::from(x.var())].not_if(!x.polarity())
    }

    // Each lane flips one candidate register in the original model.
    // If the mismatch disappears, keep that literal without a SAT call.
    // A flip inside a previously blocked cube is not a useful witness.
    // This is only a hint to skip deletions, never a reason to accept one.
    fn sensitive(
        &self,
        ts: &Transys,
        simulation: &Simulation<'_>,
        blocked: &[Vec<Lit>],
        model: impl Iterator<Item = Lit>,
        cube: &[Lit],
        query: &[Lit],
    ) -> Vec<Lit> {
        if cube.is_empty() || cube.len() > u64::BITS as usize {
            return Vec::new();
        }
        let mut values = vec![0; ts.rel.num_var()];
        for l in model {
            if l.polarity() {
                values[usize::from(l.var())] = u64::MAX;
            }
        }
        for (i, l) in cube.iter().enumerate() {
            values[usize::from(l.var())] ^= 1 << i;
        }
        // A flip changes the entire class, including reset aliases.
        for v in ts.latch().chain(ts.input()) {
            values[usize::from(v)] = read(&values, self.map(v.lit()));
        }
        simulation.evaluate_all(&mut values);
        let matches = |c: &[Lit]| c.iter().fold(!0u64, |m, &l| m & read(&values, l));
        let mut keep = !matches(query);
        for c in blocked {
            keep &= !matches(c);
        }
        cube.iter()
            .enumerate()
            .filter_map(|(i, &l)| (keep & (1 << i) != 0).then_some(l))
            .collect()
    }

    // Cover a mismatch by an input-fixed sufficient cube. Even a weak
    // generalization is safe since all cubes must subsequently be excluded
    // from reachable states by IC3.
    fn lift(
        &mut self,
        ts: &Transys,
        query: &[Lit],
        minimize: Option<(&Simulation<'_>, &[Vec<Lit>])>,
    ) -> Option<Vec<Lit>> {
        let model = |v: logicrs::Var| {
            let l = v.lit();
            (self.map(l) == l)
                .then(|| self.sat.sat_value(l).map(|b| l.not_if(!b)))
                .flatten()
        };
        let mut ass: Vec<_> = ts.input().filter_map(model).collect();
        let mut cube: Vec<_> = ts.latch().filter_map(model).collect();
        let en = self.sat.new_var().lit();
        let mut clause = vec![!en];
        clause.extend(query.iter().map(|&l| !l));
        self.sat.add_clause(&clause);
        ass.push(en);
        let fixed = ass.len();
        ass.extend_from_slice(&cube);
        if self.sat.solve_limited(&ass, 500) != Some(false) {
            return None;
        }
        cube.retain(|&l| self.sat.unsat_has(l));
        let Some((simulation, blocked)) = minimize else {
            self.sat.add_clause(&[!en]);
            return Some(cube);
        };
        // The assumptions contain the full model, including registers
        // omitted from the core. Skip the temporary activation literal.
        let model = ass[..fixed - 1].iter().chain(&ass[fixed..]).copied();
        let keep = self.sensitive(ts, simulation, blocked, model, &cube, query);
        let mut k = 0;
        while k < cube.len() {
            if keep.contains(&cube[k]) {
                k += 1;
                continue;
            }
            let a = cube.swap_remove(k);
            ass.truncate(fixed);
            ass.extend_from_slice(&cube);
            if self.sat.solve_limited(&ass, 50) != Some(false) {
                let end = cube.len();
                cube.push(a);
                cube.swap(k, end);
                k += 1;
            }
        }
        self.sat.add_clause(&[!en]);
        Some(cube)
    }
}

// After removing the output literal, simultaneous satisfaction of all
// clauses means that neither polarity is forced. Only hash the positive
// clauses as a function when this local check rules that out. On exhaustion
// keep the original clauses and rely exclusively on SAT.
fn forced(clauses: &[Vec<Lit>], trail: &mut Vec<Lit>, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    let mut choice = None;
    let mut best = usize::MAX;
    for c in clauses {
        if c.iter().any(|x| trail.contains(x)) {
            continue;
        }
        let mut open = c.iter().copied().filter(|&x| !trail.contains(&!x));
        let Some(l) = open.next() else { return true };
        let n = open.count();
        if n < best {
            best = n;
            choice = Some(l);
        }
    }
    let Some(l) = choice else { return false };
    for x in [l, !l] {
        trail.push(x);
        let ok = forced(clauses, trail, budget);
        trail.pop();
        if !ok {
            return false;
        }
    }
    true
}

impl Phase {
    // Structural hashing followed by simulation-guided SAT sweeping.
    // Neither signatures nor failed or interrupted queries justify a merge.
    fn sweep(
        &mut self,
        ts: &Transys,
        needed: Option<&[bool]>,
        stop: &impl Fn() -> bool,
    ) -> Option<()> {
        let mut rng = SmallRng::seed_from_u64(327);
        let mut values = vec![[0u64; 16]; ts.rel.num_var()];
        let mut signatures = HashMap::new();
        let mut functions = HashMap::new();
        let mut window = needed.map(|_| window::Window::new());
        for (v, cs) in ts.rel.iter().skip(1) {
            let idx = usize::from(v);
            if needed.is_some_and(|mask| !mask[idx]) {
                continue;
            }
            let l = v.lit();
            if cs.is_empty() {
                values[idx] = rng.random();
                if self.map(l) == l {
                    signatures.insert(values[idx], l);
                }
                continue;
            }
            if self.map(l) != l || stop() {
                return None;
            }
            let mut clauses = vec![];
            let mut positive = vec![];
            let mut constant = None;
            for c in cs {
                let (&out, args) = c.as_slice().split_last()?;
                let mut row: Vec<_> = args
                    .iter()
                    .map(|&a| self.map(a))
                    .filter(|&a| a != Lit::FALSE)
                    .collect();
                row.sort_unstable();
                row.dedup();
                if row.contains(&Lit::TRUE) || row.windows(2).any(|w| w[0] == !w[1]) {
                    continue;
                }
                if row.is_empty() {
                    constant = Some(Lit::constant(out.polarity()));
                    break;
                }
                if out.polarity() {
                    positive.push(row.clone());
                }
                clauses.push(row);
            }
            if let Some(a) = constant {
                self.repr[idx] = a;
                continue;
            }
            let functional = forced(&clauses, &mut vec![], &mut 64);
            if functional {
                positive.sort_unstable();
                positive.dedup();
                let alias = match positive.as_slice() {
                    [] => Some(Lit::FALSE),
                    [args] if args.len() == 1 => Some(!args[0]),
                    _ => functions.get(&positive).copied(),
                };
                if let Some(a) = alias {
                    self.repr[idx] = a;
                    continue;
                }
            }
            for c in cs {
                let (&out, args) = c.as_slice().split_last()?;
                let mut row: Vec<_> = args.iter().map(|&x| self.map(x)).collect();
                row.push(out);
                self.sat.add_clause(&row);
            }
            // Full closure needs every next-state cone. Avoid thousands
            // of speculative SAT calls over gates unrelated to the proof.
            let Some(window) = &mut window else {
                if functional {
                    functions.insert(positive, l);
                }
                continue;
            };
            let mut sig = [0u64; 16];
            for row in &positive {
                let mut mask = [u64::MAX; 16];
                for &x in row {
                    for (b, y) in mask.iter_mut().zip(values[usize::from(x.var())]) {
                        *b &= if x.polarity() { !y } else { y };
                    }
                }
                for (b, y) in sig.iter_mut().zip(mask) {
                    *b |= y;
                }
            }
            values[idx] = sig;
            // Rare events can give many independent gates the same
            // constant signature. Keep their exact definitions instead.
            if sig != [0; 16]
                && sig != [u64::MAX; 16]
                && let Some(a) = signatures
                    .get(&sig)
                    .copied()
                    .or_else(|| signatures.get(&sig.map(|x| !x)).map(|&x| !x))
                && window.equivalent(self, ts, a, l)
            {
                self.repr[idx] = a;
            } else {
                signatures.insert(sig, l);
            }
            if functional {
                functions.insert(positive, self.repr[idx]);
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinguish_free_outputs_from_functions() {
        let mut ts = Transys::new();
        let x = ts.new_var().lit();
        let y = ts.new_var().lit();
        let xor = [vec![x, y], vec![!x, !y], vec![!x, y], vec![x, !y]];
        assert!(forced(&xor, &mut vec![], &mut 64));
        assert!(!forced(&xor[..3], &mut vec![], &mut 64));
        assert!(!forced(&xor, &mut vec![], &mut 0));
    }

    #[test]
    fn flips_propagate_through_aliases_and_respect_earlier_blocks() {
        let mut ts = Transys::new();
        let ready = ts.new_var();
        let guard = ts.new_var();
        let alias = ts.new_var();
        let input = ts.new_var();
        ts.add_input(input);
        ts.add_latch(ready, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(guard, Some(Lit::FALSE), ready.lit());
        ts.add_latch(alias, Some(Lit::FALSE), input.lit());
        let cube: Vec<_> = (0..65)
            .map(|_| {
                let v = ts.new_var();
                ts.add_latch(v, Some(Lit::FALSE), input.lit());
                !v.lit()
            })
            .collect();
        let reset = Reset {
            ready: ready.lit(),
            guard: guard.lit(),
            pairs: vec![(alias.lit(), !cube[63])],
        };
        let query = ts
            .rel
            .new_and([input.lit(), guard.lit(), !alias.lit(), cube[0]]);
        ts.bad.push(query);
        let phase = Phase::new(&ts, &reset, true, CaDiCaL::new());
        let simulation = Simulation::new(&ts);
        let flipped = |n, blocked: &[Vec<Lit>]| {
            phase.sensitive(
                &ts,
                &simulation,
                blocked,
                std::iter::once(input.lit()).chain(cube.iter().copied()),
                &cube[..n],
                &[query],
            )
        };
        assert_eq!(flipped(64, &[]), [cube[0], cube[63]]);
        assert_eq!(flipped(64, &[vec![!cube[0]]]), [cube[63]]);
        assert!(flipped(65, &[]).is_empty());
        assert!(flipped(0, &[]).is_empty());
    }

    #[test]
    fn check_reset_entry_and_inductive_phase_separately() {
        let mut ts = Transys::new();
        let r = ts.new_var();
        let g = ts.new_var();
        let x = ts.new_var();
        let y = ts.new_var();
        let z = ts.new_var();
        let i = ts.new_var();
        ts.add_input(i);
        ts.add_latch(r, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(g, Some(Lit::FALSE), r.lit());
        ts.add_latch(z, Some(Lit::FALSE), Lit::FALSE);
        ts.add_latch(x, Some(Lit::FALSE), i.lit());
        let flip = ts.rel.new_and([g.lit(), z.lit()]);
        let next = ts.rel.new_xor(i.lit(), flip);
        ts.add_latch(y, Some(Lit::TRUE), next);
        let diff = ts.rel.new_xor(x.lit(), y.lit());
        ts.bad.push(ts.rel.new_and([g.lit(), diff]));
        let reset = Reset::propose(&ts).unwrap();
        assert_eq!(reset.pairs.len(), 1);
        let cubes = reset.project(&ts, || false).unwrap();
        assert_eq!(cubes, vec![vec![z.lit()]]);
        assert!(reset.project(&ts, || true).is_none());
        // An erroneous transition when r is high and g is low cannot
        // be justified by the equality proposed for the active phase.
        let mut unsafe_ts = ts.clone();
        unsafe_ts.next.insert(y, !i.lit());
        assert!(reset.project(&unsafe_ts, || false).is_none());
        for bad in [!r.lit(), ts.rel.new_and([r.lit(), !g.lit()]), g.lit()] {
            ts.bad[0] = bad;
            assert!(reset.project(&ts, || false).is_none());
        }
    }
}
