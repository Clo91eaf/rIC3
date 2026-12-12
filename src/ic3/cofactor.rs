//! Strengthen the property by excluding every one-step predecessor of bad.
//! When few inputs select a wide datapath, fixing the selectors before
//! rebuilding the logic exposes common subexpressions across time frames.
mod bank;
mod cut;
mod ring;
use super::IC3;
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use giputils::hash::{GHashMap, GHashSet};
use logicrs::{DagCnf, Lit, LitVec, Var, satif::Satif};

fn get(m: &[Lit], l: Lit) -> Lit {
    m[usize::from(l.var())].not_if(!l.polarity())
}

#[derive(Default)]
struct Builder {
    cache: GHashMap<Vec<Lit>, Lit>,
}
impl Builder {
    fn and(&mut self, out: &mut DagCnf, terms: impl Iterator<Item = Lit>) -> Lit {
        let mut args = vec![];
        for x in terms {
            if x == Lit::FALSE {
                return x;
            }
            if x != Lit::TRUE {
                args.push(x);
            }
        }
        args.sort_unstable();
        args.dedup();
        if args.is_empty() {
            return Lit::TRUE;
        }
        if args.len() == 1 {
            return args[0];
        }
        if args.windows(2).any(|w| w[0] == !w[1]) {
            return Lit::FALSE;
        }
        *self
            .cache
            .entry(args)
            .or_insert_with_key(|key| out.new_and(key.iter().copied()))
    }

    fn eval(&mut self, src: &DagCnf, out: &mut DagCnf, m: &mut [Lit], gates: &[Var]) -> Option<()> {
        let mut terms = vec![];
        for &v in gates {
            terms.clear();
            for clause in &src[v] {
                let (&last, args) = clause.as_slice().split_last()?;
                if last.polarity() {
                    terms.push(!self.and(out, args.iter().map(|&l| !get(m, l))));
                }
            }
            m[usize::from(v)] = !self.and(out, terms.iter().copied());
            if self.cache.len() > 300_000 {
                return None;
            }
        }
        Some(())
    }
}

// Gate substitution must preserve all legal evaluations. If the output
// can take either value for the same arguments, abandon the attempt.
fn functional(ts: &Transys) -> bool {
    let leaves: GHashSet<_> = ts.input().chain(ts.latch()).collect();
    for (v, clauses) in ts.rel.iter().skip(1) {
        if clauses.is_empty() {
            if !leaves.contains(&v) {
                return false;
            }
            continue;
        }
        let deps = ts.rel.dep(v);
        if leaves.contains(&v)
            || deps.iter().any(|&d| d >= v)
            || clauses.iter().any(|c| c.is_empty() || c.last().var() != v)
        {
            return false;
        }
        // With the output removed, both values are possible iff the
        // remaining clauses are jointly satisfiable.
        let args = |c: &logicrs::LitFixedVec| c.len() as usize - 1;
        if deps.len() > 6 {
            let units: GHashSet<_> = clauses
                .iter()
                .filter(|c| args(c) == 1)
                .map(|c| c[0])
                .collect();
            if !clauses
                .iter()
                .any(|c| c.as_slice()[..args(c)].iter().all(|&l| units.contains(&!l)))
            {
                return false;
            }
        } else {
            let masks = [
                0xaaaaaaaaaaaaaaaau64,
                0xcccccccccccccccc,
                0xf0f0f0f0f0f0f0f0,
                0xff00ff00ff00ff00,
                0xffff0000ffff0000,
                0xffffffff00000000,
            ];
            let mut ambiguous = !0u64;
            for c in clauses {
                let mut satisfied = 0;
                for &l in &c.as_slice()[..args(c)] {
                    let Some(j) = deps.iter().position(|&d| d == l.var()) else {
                        return false;
                    };
                    satisfied |= if l.polarity() { masks[j] } else { !masks[j] };
                }
                ambiguous &= satisfied;
            }
            if ambiguous != 0 {
                return false;
            }
        }
    }
    true
}

fn gates(src: &DagCnf, cone: &GHashSet<Var>) -> Vec<Var> {
    src.iter()
        .skip(1)
        .filter_map(|(v, c)| (!c.is_empty() && cone.contains(&v)).then_some(v))
        .collect()
}

fn assign(m: &mut [Lit], vars: &[Var], value: usize) {
    for (j, &v) in vars.iter().enumerate() {
        m[usize::from(v)] = Lit::constant(value & (1 << j) != 0);
    }
}

fn preimage(ts: &Transys) -> Option<(Transys, Lit)> {
    let bad = ts.bad[0];
    let cone = ts.rel.fanins([bad.var()]);
    let obs: Vec<_> = ts.latch().filter(|v| cone.contains(v)).collect();
    let before = ts.rel.fanins(obs.iter().map(|v| ts.next(v.lit()).var()));
    let x: Vec<_> = ts.input().filter(|v| before.contains(v)).collect();
    let y: Vec<_> = ts.input().filter(|v| cone.contains(v)).collect();
    if x.is_empty() || x.len() + y.len() > 6 || !functional(ts) {
        return None;
    }
    let mut aug = ts.clone();
    let mut builder = Builder::default();
    let prefix = gates(&ts.rel, &before);
    let suffix = gates(&ts.rel, &cone);
    let mut safe = vec![];
    let mut m = vec![Lit::FALSE; ts.rel.num_var()];
    for i in 0..1 << x.len() {
        for v in ts.latch() {
            m[usize::from(v)] = v.lit();
        }
        assign(&mut m, &x, i);
        builder.eval(&ts.rel, &mut aug.rel, &mut m, &prefix)?;
        let updates: Vec<_> = obs.iter().map(|v| get(&m, ts.next(v.lit()))).collect();
        for (&v, l) in obs.iter().zip(updates) {
            m[usize::from(v)] = l;
        }
        // Inputs in the two frames are independent, including inputs
        // shared by the property and a next-state function.
        for j in 0..1 << y.len() {
            assign(&mut m, &y, j);
            builder.eval(&ts.rel, &mut aug.rel, &mut m, &suffix)?;
            safe.push(!get(&m, bad));
        }
    }
    let inv = builder.and(&mut aug.rel, safe.into_iter());
    aug.bad = LitVec::from(aug.rel.new_or([bad, !inv]));
    Some((aug, inv))
}

// Restrict the additional pass to dense datapaths with comparatively
// few inputs and fully specified initial registers.
pub(super) fn mirror_candidate(ts: &Transys) -> bool {
    (16..128).contains(&ts.input.len())
        && ts.latch.len() >= 128
        && ts.constraint.is_empty()
        && ts.bad.len() == 1
        && ts.rel.num_var() > 16 * ts.latch.len()
        && ts.rel.num_var() <= 30_000
        && ts.init.len() == ts.latch.len()
}

// Registers driven by the same input multiplexer can represent two
// copies of the same word. Rename each self-reference to a common
// placeholder when hashing the update, only for cones with no other
// register. Initial values must match as well.
fn mirrored(ts: &Transys) -> Option<Vec<(Var, Var)>> {
    let mut tmp = DagCnf::new();
    tmp.new_var_to(ts.max_var());
    let hold = tmp.new_var().lit();
    let mut groups = GHashMap::default();
    let mut m = vec![Lit::FALSE; ts.rel.num_var()];
    let mut builder = Builder::default();
    for v in ts.input() {
        m[usize::from(v)] = v.lit();
    }
    let mut pairs = vec![];
    let mut budget = 1_500_000usize;
    for v in ts.latch() {
        let Some(init) = ts.init(v).and_then(|l| l.try_constant()) else {
            continue;
        };
        let update = ts.next(v.lit());
        let cone = ts.rel.fanins([update.var()]);
        budget = budget.checked_sub(cone.len())?;
        if cone.len() > 64 || ts.latch().any(|u| u != v && cone.contains(&u)) {
            continue;
        }
        m[usize::from(v)] = hold;
        let mut local = cone
            .into_iter()
            .filter(|&x| !ts.rel[x].is_empty() && !x.is_constant())
            .collect::<Vec<_>>();
        local.sort_unstable();
        builder.eval(&ts.rel, &mut tmp, &mut m, &local)?;
        let key = (init, get(&m, update));
        if let Some(&first) = groups.get(&key) {
            pairs.push((v, first));
        } else {
            groups.insert(key, v);
        }
    }
    Some(pairs)
}

impl IC3 {
    pub(super) fn cofactor_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !ts.constraint.is_empty()
            || ts.latch.len() < 128
            || (ts.input.len() < 128 && !mirror_candidate(ts))
            || ts.rel.num_var() > 30_000
            || self.is_interrupted()
        {
            return None;
        }
        if let Some(proof) = bank::prove(ts, || self.is_interrupted()) {
            return Some(proof);
        }
        let (mut aug, mut inv) = preimage(ts)?;
        let pairs = if mirror_candidate(ts) {
            let pairs = mirrored(ts)?;
            if pairs.len() < 16 {
                return None;
            }
            let mut terms = vec![inv];
            for &(v, w) in &pairs {
                terms.push(!aug.rel.new_xor(v.lit(), w.lit()));
            }
            inv = aug.rel.new_and(terms);
            aug.bad[0] = aug.rel.new_or([ts.bad[0], !inv]);
            pairs
        } else {
            vec![]
        };
        let mut init = cadical::CaDiCaL::new();
        aug.load_trans(&mut init, true);
        aug.load_init(&mut init);
        if init.solve_limited(&[aug.bad[0]], 2000) != Some(false) {
            return None;
        }
        let cone = aug.rel.fanins([inv.var()]);
        if ts.input().any(|v| cone.contains(&v)) {
            return None;
        }
        let obs: Vec<_> = ts.latch().filter(|v| cone.contains(v)).collect();
        let formula = gates(&aug.rel, &cone);
        let mut freq = vec![0usize; ts.rel.num_var()];
        let mut budget = if pairs.is_empty() {
            500_000usize
        } else {
            2_000_000usize
        };
        for &v in &obs {
            let support = ts.rel.fanins([ts.next(v.lit()).var()]);
            budget = budget.checked_sub(support.len())?;
            for u in support {
                freq[usize::from(u)] += 1;
            }
        }
        let mut split: Vec<_> = ts
            .input()
            .chain(ts.latch())
            .filter(|&v| freq[usize::from(v)] >= 16 && (pairs.is_empty() || ts.input.contains(&v)))
            .collect();
        split.sort_by_key(|&v| std::cmp::Reverse(freq[usize::from(v)]));
        split.truncate(6);
        let mut step = DagCnf::new();
        step.new_var_to(ts.max_var());
        let mut builder = Builder::default();
        let mut obligations = vec![];
        let trans: Vec<_> = ts
            .rel
            .iter()
            .skip(1)
            .filter_map(|(v, c)| (!c.is_empty() && freq[usize::from(v)] != 0).then_some(v))
            .collect();
        for case in 0..1 << split.len() {
            if self.is_interrupted() {
                return None;
            }
            let mut m = vec![Lit::FALSE; aug.rel.num_var()];
            for v in ts.input().chain(ts.latch()) {
                m[usize::from(v)] = v.lit();
            }
            // Pair equalities are conjuncts of the invariant. Substitute
            // them only in the current state. Every next-state equality
            // must still follow from the actual register updates.
            for &(v, w) in &pairs {
                m[usize::from(v)] = w.lit();
            }
            assign(&mut m, &split, case);
            builder.eval(&aug.rel, &mut step, &mut m, &formula)?;
            let now = get(&m, inv);
            builder.eval(&ts.rel, &mut step, &mut m, &trans)?;
            let updates: Vec<_> = obs.iter().map(|v| get(&m, ts.next(v.lit()))).collect();
            for (&v, l) in obs.iter().zip(updates) {
                m[usize::from(v)] = l;
            }
            builder.eval(&aug.rel, &mut step, &mut m, &formula)?;
            obligations.push([now, !get(&m, inv)]);
        }
        let mut check = cadical::CaDiCaL::new();
        for _ in 0..step.num_var() {
            check.new_var();
        }
        for clause in step.clause() {
            check.add_clause(clause);
        }
        for query in obligations {
            if self.is_interrupted() || check.solve_limited(&query, 1000) != Some(false) {
                return None;
            }
        }
        Some(BlProof::new(aug))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ic3::IC3Config, transys::unroll::TransysUnroll};
    use logicrs::VarSymbols;
    use rand::{RngExt, SeedableRng, rngs::SmallRng};

    #[test]
    fn mirrored_updates_must_agree_on_hold_reset_and_data() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let regs = [
            ts.new_var(),
            ts.new_var(),
            ts.new_var(),
            ts.new_var(),
            ts.new_var(),
        ];
        for (i, &v) in regs.iter().enumerate() {
            let old = if i == 4 { regs[1] } else { v };
            let next = ts.rel.new_and([old.lit(), input.lit().not_if(i == 3)]);
            ts.add_latch(v, Some(Lit::constant(i == 2)), next);
        }
        assert_eq!(mirrored(&ts).unwrap(), vec![(regs[1], regs[0])]);
    }

    #[test]
    fn all_predecessors_match_a_direct_two_frame_query() {
        let mut rng = SmallRng::seed_from_u64(42);
        let mut tested = 0;
        for _ in 0..256 {
            let mut ts = Transys::new();
            let mut pool = vec![];
            for _ in 0..2 {
                let v = ts.new_var();
                ts.add_input(v);
                pool.push(v.lit());
            }
            let state = [ts.new_var(), ts.new_var(), ts.new_var()];
            pool.extend(state.iter().map(|v| v.lit()));
            for _ in 0..10 {
                let a = pool[rng.random_range(0..pool.len())].not_if(rng.random());
                let b = pool[rng.random_range(0..pool.len())].not_if(rng.random());
                pool.push(if rng.random() {
                    ts.rel.new_and([a, b])
                } else {
                    ts.rel.new_xor(a, b)
                });
            }
            for v in state {
                ts.add_latch(
                    v,
                    None,
                    pool[rng.random_range(0..pool.len())].not_if(rng.random()),
                );
            }
            ts.bad.push(ts.rel.new_xor(pool[0], pool[2]));
            let Some((aug, inv)) = preimage(&ts) else {
                continue;
            };
            tested += 1;
            let mut solver = cadical::CaDiCaL::new();
            let mut u = TransysUnroll::new(&aug);
            u.unroll();
            u.load_trans(&mut solver, 0, true);
            u.load_trans(&mut solver, 1, true);
            let bad_next = u.lit_next(ts.bad[0], 1);
            for i in 0..8 {
                let mut a: Vec<_> = state
                    .iter()
                    .enumerate()
                    .map(|(j, v)| v.lit().not_if(i & (1 << j) == 0))
                    .collect();
                a.push(bad_next);
                let unsafe_next = solver.solve(&a);
                *a.last_mut().unwrap() = inv.not_if(unsafe_next);
                assert!(solver.solve(&a));
                *a.last_mut().unwrap() = inv.not_if(!unsafe_next);
                assert!(!solver.solve(&a));
            }
        }
        assert!(tested > 50);
    }

    #[test]
    fn check_initial_state_and_closure_before_accepting() {
        for variant in 0..3 {
            let mut ts = Transys::new();
            let input = ts.new_var();
            ts.add_input(input);
            let x = ts.new_var();
            let y = ts.new_var();
            let z = ts.new_var();
            let nx = ts.rel.new_and([input.lit(), y.lit()]);
            ts.add_latch(x, Some(Lit::constant(variant == 1)), nx);
            ts.add_latch(
                y,
                Some(Lit::FALSE),
                if variant == 2 { z.lit() } else { y.lit() },
            );
            ts.add_latch(z, Some(Lit::TRUE), z.lit());
            for _ in 0..128 {
                let i = ts.new_var();
                ts.add_input(i);
                let v = ts.new_var();
                ts.add_latch(v, None, i.lit());
            }
            ts.bad.push(x.lit());
            let engine = IC3::new(IC3Config::default(), ts, VarSymbols::default());
            assert_eq!(engine.cofactor_proof().is_some(), variant == 0);
        }
    }
}
