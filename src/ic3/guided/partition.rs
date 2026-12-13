//! Check two-step induction or compute a backward closure. Abstract
//! large functions of a single word by dropping their defining clauses.
//! Each abstract model selects a case, not a concrete counterexample.
//! Restore definitions for the remaining cone before excluding a case.
mod backward;
mod projection;
mod units;
use super::idx;
use crate::transys::{Transys, TransysIf};
pub(super) use backward::Samples;
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};

// Relational encodings put their control bits first. In a functional
// encoding the data words may precede the control bits instead. Either
// grouping is sound: it affects only where the abstraction is cut.
fn word_latches(ts: &Transys, prefix: usize) -> &[Var] {
    let n = ts.latch.len();
    if ts.constraint.is_empty() {
        &ts.latch[prefix..]
    } else {
        &ts.latch[..n - prefix]
    }
}

#[derive(Clone, Copy)]
enum Query<'a> {
    TwoSteps,
    Predecessors {
        target: Lit,
        predicates: &'a [Lit],
        region: &'a [Lit],
        input: usize,
    },
}

impl Query<'_> {
    fn depth(self) -> usize {
        match self {
            Self::TwoSteps => 2,
            Self::Predecessors { .. } => 1,
        }
    }
}

enum Case {
    Excluded,
    Possible(Vec<Lit>),
}

// A core excludes one combination of gate values in *every* predecessor
// query on this circuit. New targets append gates, changing the frame
// stride but never the old gate definitions or the latch transitions.
#[derive(Default)]
struct Refutations {
    clauses: Vec<Vec<(usize, Lit)>>,
}

impl Refutations {
    fn excludes(&self, stride: usize, vals: &[i8]) -> bool {
        self.clauses.iter().any(|c| {
            c.iter().all(|&(frame, l)| {
                vals[frame * stride + idx(l)] == if l.polarity() { -1 } else { 1 }
            })
        })
    }

    fn record(&mut self, stride: usize, solver: &CaDiCaL, indices: &[usize], assumptions: &[Lit]) {
        // Only the assumptions on the circuit boundary are eligible.
        // The sample-specific query below never contributes a clause.
        let mut c = Vec::new();
        for (&i, &a) in indices.iter().zip(assumptions) {
            if solver.unsat_has(a) {
                c.push((i / stride, Var::new(i % stride).lit().not_if(a.polarity())));
                if c.len() > 256 {
                    return;
                }
            }
        }
        if !c.is_empty() && self.clauses.len() < 2048 {
            self.clauses.push(c);
        }
    }

    // Add prior consequences before elimination, only if the remaining
    // variables already occur in this query. An empty clause refutes it.
    fn strengthen(&self, stride: usize, fixed: &[i8], needed: &[bool], cnf: &mut Vec<Vec<Lit>>) {
        'core: for c in &self.clauses {
            let mut residual = Vec::new();
            for &(frame, l) in c {
                let i = frame * stride + idx(l);
                let x = Var::new(i).lit().not_if(!l.polarity());
                match value(fixed, x) {
                    -1 => (),
                    0 if needed[i] => residual.push(x),
                    _ => continue 'core,
                }
            }
            cnf.push(residual);
        }
    }
}

struct Window<'a> {
    ts: &'a Transys,
    stride: usize,
    next: Vec<Option<Lit>>,
}

impl<'a> Window<'a> {
    fn new(ts: &'a Transys) -> Self {
        let stride = ts.rel.num_var();
        let mut next = vec![None; stride];
        for v in ts.latch() {
            next[usize::from(v)] = Some(ts.next(v.lit()));
        }
        Self { ts, stride, next }
    }

    // Substitute latches at frame boundaries. Each remaining gate and
    // input has a distinct variable in each frame. Constants are shared.
    fn at(&self, mut l: Lit, mut k: usize) -> Lit {
        while k > 0 {
            let Some(x) = self.next[idx(l)] else { break };
            l = x.not_if(!l.polarity());
            k -= 1;
        }
        if idx(l) == 0 {
            l
        } else {
            Var::new(k * self.stride + idx(l))
                .lit()
                .not_if(!l.polarity())
        }
    }

    // The grouping affects only which clauses we omit and which
    // predicates to split on. No word-level semantics are assumed.
    fn abstraction(&self, query: Query) -> (Vec<Vec<Lit>>, Vec<Lit>, Vec<usize>) {
        let ts = self.ts;
        let n = self.stride;
        let mut group = vec![0; n];
        let mut size = vec![0usize; n];
        let mut refs = vec![0usize; n];
        let (prefix, offset) = match query {
            Query::Predecessors { region, input, .. } if !region.is_empty() => {
                (region.len(), input)
            }
            _ => (ts.latch.len() % 32, 0),
        };
        for (j, &v) in word_latches(ts, prefix).iter().enumerate() {
            group[usize::from(v)] = 1 + j / 32;
        }
        for (v, _) in ts.rel.iter().skip(1) {
            let i = usize::from(v);
            let mut word = None;
            for &d in ts.rel.dep(v) {
                let j = usize::from(d);
                size[i] = (size[i] + size[j] + 1).min(161);
                let g = group[j];
                word = Some(if word.is_none_or(|x| x == g) { g } else { 0 });
            }
            if let Some(g) = word {
                group[i] = g;
            }
        }
        let mut needed = vec![false; (query.depth() + 1) * n];
        let mut cnf = vec![vec![Lit::TRUE]];
        let target = match query {
            Query::TwoSteps => ts.bad[0],
            Query::Predecessors {
                target,
                predicates,
                region,
                ..
            } => {
                cnf.extend(region.iter().map(|&l| vec![l]));
                // Current states already in the backward set need no expansion.
                cnf.push(vec![!ts.bad[0]]);
                needed[idx(ts.bad[0])] = true;
                for &l in predicates {
                    needed[idx(l)] = true;
                }
                target
            }
        };
        let bad = self.at(target, query.depth());
        cnf.insert(0, vec![bad]);
        needed[idx(bad)] = true;
        for i in (1..needed.len()).rev() {
            if !needed[i] {
                continue;
            }
            let j = i % n;
            if group[j] != 0 && size[j] > 160 {
                continue;
            }
            let v = Var::new(j);
            for c in &ts.rel[v] {
                cnf.push(c.iter().map(|&l| self.at(l, i / n)).collect());
            }
            for &d in ts.rel.dep(v) {
                let m = idx(self.at(d.lit(), i / n));
                needed[m] = true;
                if i < n && group[j] == 0 && group[m] != 0 {
                    refs[m] += 1;
                }
            }
        }
        // Shared predicates that feed mixed-word logic often select
        // program branches. Include one input word to distinguish actions.
        let mut guards: Vec<_> = match query {
            Query::Predecessors { predicates, .. } => predicates.to_vec(),
            Query::TwoSteps => ts
                .rel
                .var_iter_woc()
                .filter(|&v| {
                    let j = usize::from(v);
                    refs[j] >= 10 && (5..=160).contains(&size[j])
                })
                .map(|v| v.lit())
                .collect(),
        };
        guards.extend(ts.input().skip(offset).take(32).map(|v| v.lit()));
        if matches!(query, Query::TwoSteps) {
            group.clear();
        } else {
            for (g, size) in group.iter_mut().zip(size) {
                if size <= 160 {
                    *g = 0;
                }
            }
        }
        (cnf, guards, group)
    }

    // Values are either case assumptions or consequences of unit
    // propagation. A clause satisfied by these values needs no further
    // expansion. An omitted clause can only weaken the query.
    fn check_case(
        &self,
        vals: &[i8],
        groups: &[usize],
        sample: Option<&[Lit]>,
        mut cache: Option<&mut Refutations>,
        stop: &impl Fn() -> bool,
    ) -> Option<Case> {
        if cache
            .as_ref()
            .is_some_and(|c| c.excludes(self.stride, vals))
        {
            return Some(Case::Excluded);
        }
        let mut indices = vec![];
        let mut boundary = vec![];
        // The outer solver reuses the projected control relation. Here
        // we discard the solver after just one branch, often after a
        // handful of assumption queries on different word cones.
        let mut solver = if cache.is_some() {
            CaDiCaL::without_inprocessing()
        } else {
            CaDiCaL::new()
        };
        solver.new_var_to(Var::CONST);
        solver.add_clause(&[Lit::TRUE]);
        // SAT variable zero is already reserved for the constant. Every
        // circuit variable gets a fresh positive index, so zero can mark
        // unseen entries in this per-case table.
        let mut map = vec![Var::CONST; vals.len()];
        let mut stack: Vec<_> = vals
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| (b != 0).then_some(i))
            .collect();
        let mut clause = vec![];
        let mut steps = 0;
        // Expand mixed logic first, then one large word cone at a time.
        // With some gates still free, only UNSAT can settle this case.
        let n = if groups.is_empty() {
            1
        } else {
            1 + self.ts.latch.len().div_ceil(32)
        };
        let mut queues = vec![Vec::new(); n];
        let mut open = vec![false; n];
        open[0] = true;
        let mut previous = None;
        loop {
            while let Some(i) = stack.pop() {
                let g = groups.get(i).copied().unwrap_or(0);
                if !open[g] {
                    queues[g].push(i);
                    continue;
                }
                steps += 1;
                if steps % 4096 == 0 && stop() {
                    return None;
                }
                let v = Var::new(i % self.stride);
                'clause: for c in &self.ts.rel[v] {
                    clause.clear();
                    for &l in c {
                        let a = self.at(l, i / self.stride);
                        match value(vals, a) {
                            1 => continue 'clause,
                            b if b == 0 || cache.is_some() => clause.push(a),
                            _ => (),
                        }
                    }
                    for l in &mut clause {
                        let j = idx(*l);
                        if map[j].is_constant() {
                            let v = solver.new_var();
                            map[j] = v;
                            if vals[j] == 0 {
                                stack.push(j);
                            } else {
                                // Keep false literals in retained clauses and
                                // pass their assignments as assumptions. Thus
                                // every permanent clause is an original gate
                                // clause, independent of this case.
                                indices.push(j);
                                boundary.push(v.lit().not_if(vals[j] < 0));
                            }
                        }
                        *l = map[j].lit().not_if(!l.polarity());
                    }
                    solver.add_clause(&clause);
                }
            }
            let Some((_, group)) = queues
                .iter()
                .enumerate()
                .filter(|(_, q)| !q.is_empty())
                .map(|(g, q)| (q.len(), g))
                .min()
            else {
                break;
            };
            if previous.is_some_and(|last| solver.num_var() > last + 500) {
                if solver.solve_limited(&boundary, 2000) == Some(false) {
                    if let Some(c) = cache.as_mut() {
                        c.record(self.stride, &solver, &indices, &boundary);
                    }
                    return Some(Case::Excluded);
                }
                previous = Some(solver.num_var());
            }
            previous.get_or_insert(0);
            open[group] = true;
            stack = std::mem::take(&mut queues[group]);
        }
        if !solver.solve_limited(&boundary, 100_000)? {
            if let Some(c) = cache {
                c.record(self.stride, &solver, &indices, &boundary);
            }
            return Some(Case::Excluded);
        }
        let Some(sample) = sample else {
            return Some(Case::Possible(vec![]));
        };
        // A sampled state agrees with the control predicates. Test whether
        // additional data bits can distinguish it from this predecessor.
        // The bits become new obligations and are never assumed globally.
        let mut assumptions = vec![];
        let mut original = vec![];
        for &l in sample {
            match value(vals, l) {
                -1 => return Some(Case::Possible(vec![l])),
                0 => {
                    let x = map[idx(l)];
                    if !x.is_constant() {
                        assumptions.push(x.lit().not_if(!l.polarity()));
                        original.push(l);
                    }
                }
                _ => (),
            }
        }
        boundary.extend_from_slice(&assumptions);
        if solver.solve_limited(&boundary, 100_000)? {
            return None;
        }
        let core = assumptions
            .into_iter()
            .zip(original)
            .filter_map(|(a, l)| solver.unsat_has(a).then_some(l))
            .collect::<Vec<_>>();
        (!core.is_empty()).then_some(Case::Possible(core))
    }

    fn base(&self, frames: usize, stop: &impl Fn() -> bool) -> Option<()> {
        let mut vals = vec![0; frames * self.stride];
        set(&mut vals, Lit::TRUE);
        for v in self.ts.latch() {
            if let Some(init) = self.ts.init(v) {
                set(&mut vals, v.lit().not_if(!init.try_constant()?));
            }
        }
        for k in 0..frames {
            let bad = self.at(self.ts.bad[0], k);
            if value(&vals, bad) < 0 {
                continue;
            }
            let old = vals[idx(bad)];
            set(&mut vals, bad);
            if !matches!(
                self.check_case(&vals, &[], None, None, stop)?,
                Case::Excluded
            ) {
                return None;
            }
            vals[idx(bad)] = old;
        }
        Some(())
    }
}

fn value(vals: &[i8], l: Lit) -> i8 {
    if l.polarity() {
        vals[idx(l)]
    } else {
        -vals[idx(l)]
    }
}
fn set(vals: &mut [i8], l: Lit) {
    vals[idx(l)] = if l.polarity() { 1 } else { -1 };
}

fn propagate(cnf: &[Vec<Lit>], vals: &mut [i8]) -> Option<()> {
    for _ in 0..30 {
        let mut changed = false;
        'clause: for c in cnf.iter().chain(cnf.iter().rev()) {
            let mut unit = None;
            for &l in c {
                match value(vals, l) {
                    1 => continue 'clause,
                    0 if unit.replace(l).is_some() => continue 'clause,
                    _ => (),
                }
            }
            set(vals, unit?);
            changed = true;
        }
        if !changed {
            break;
        }
    }
    Some(())
}

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<usize> {
    if ts.bad.len() != 1 || stop() {
        return None;
    }
    let window = Window::new(ts);

    let n = enumerate(
        &window,
        Query::TwoSteps,
        &stop,
        &mut Refutations::default(),
        |vals, groups, _| {
            matches!(
                window.check_case(vals, groups, None, None, &stop)?,
                Case::Excluded
            )
            .then_some(usize::MAX)
        },
    )?;
    window.base(2, &stop)?;
    Some(n)
}

// Each case must be refuted or covered by a new backward obligation.
// Returning a shorter prefix blocks all assignments sharing that prefix.
fn enumerate(
    window: &Window,
    query: Query,
    stop: &impl Fn() -> bool,
    cache: &mut Refutations,
    mut cover: impl FnMut(&[i8], &[usize], &mut Refutations) -> Option<usize>,
) -> Option<usize> {
    let (mut cnf, guards, groups) = window.abstraction(query);
    // Reuse unit consequences common to all branches. Keep the original
    // variables for expanding gates, even when a clause is now satisfied.
    let mut fixed = vec![0; (query.depth() + 1) * window.stride];
    if propagate(&cnf, &mut fixed).is_none() {
        return Some(0);
    }

    // The abstraction emits definitions from outputs to inputs. Once a
    // clause is satisfied, it no longer requires the definitions of its
    // inputs. Keep residual clauses of fixed gates and follow the inputs
    // of guards and retained clauses. Dropping any extra definition only
    // weakens this query. check_case() still uses the original circuit.
    let mut needed = vec![false; fixed.len()];
    for &g in &guards {
        needed[idx(g)] = true;
    }
    cnf.retain_mut(|c| {
        let output = idx(*c.last().unwrap());
        if (fixed[output] == 0 && !needed[output]) || c.iter().any(|&l| value(&fixed, l) > 0) {
            return false;
        }
        c.retain(|&l| value(&fixed, l) == 0);
        for &l in c.iter() {
            needed[idx(l)] = true;
        }
        true
    });
    cache.strengthen(window.stride, &fixed, &needed, &mut cnf);
    drop(needed);

    let mut solver = CaDiCaL::new();
    solver.new_var_to(Var::CONST);
    let mut map = vec![None; (query.depth() + 1) * window.stride];
    let mut original = vec![0];
    let mut remap = |l: Lit, s: &mut CaDiCaL| {
        map[idx(l)]
            .get_or_insert_with(|| {
                original.push(idx(l));
                s.new_var().lit()
            })
            .not_if(!l.polarity())
    };
    let mut outer = vec![];
    let mut clause = vec![];
    for c in &cnf {
        clause.clear();
        clause.extend(c.iter().map(|&l| remap(l, &mut solver)));
        if groups.is_empty() {
            solver.add_clause(&clause);
        } else {
            outer.push(clause.clone());
        }
    }
    let mut split: Vec<_> = guards.iter().map(|&l| remap(l, &mut solver)).collect();
    drop(map);
    let mut units = (!outer.is_empty()).then(|| units::Units::new(&outer, original));
    let original_split = split.clone();
    if !outer.is_empty() {
        projection::load(outer, &mut split, &mut solver);
    }
    // Satisfied clauses were removed, so pass known guard values explicitly.
    for (&g, &a) in guards.iter().zip(&split) {
        let b = value(&fixed, g);
        if b != 0 {
            solver.add_clause(&[a.not_if(b < 0)]);
        }
    }

    let mut vals = fixed.clone();
    let mut choices = Vec::with_capacity(guards.len());
    let limit = match query {
        Query::TwoSteps => 128,
        Query::Predecessors { .. } => 256,
    };
    for cases in 0..limit {
        if stop() {
            return None;
        }
        if !solver.solve_limited(&[], 20_000)? {
            return Some(cases);
        }
        vals.copy_from_slice(&fixed);
        let mut block = vec![];
        choices.clear();
        for ((&g, &a), &original) in guards.iter().zip(&split).zip(&original_split) {
            let b = solver.sat_value(a)?;
            if value(&fixed, g.not_if(!b)) < 0 {
                return None;
            }
            block.push(a.not_if(b));
            // The unit propagator uses the same choices on the
            // unprojected clauses, with their original numbering.
            choices.push(original.not_if(b));
            set(&mut vals, g.not_if(!b));
        }
        if let Some(u) = &mut units {
            u.apply(&choices, &mut vals)?;
        } else {
            propagate(&cnf, &mut vals)?;
        }
        block.truncate(cover(&vals, &groups, cache)?);
        solver.add_clause(&block);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn core_keeps_frame_and_sign_after_new_targets_are_appended() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let q = ts.new_var();
        ts.add_latch(q, None, !input.lit());
        let gate = ts.rel.new_and([q.lit(), input.lit()]);
        let mut cache = Refutations::default();
        let old = Window::new(&ts);
        let mut vals = vec![0; 2 * old.stride];
        set(&mut vals, input.lit());
        set(&mut vals, old.at(gate, 1));
        assert!(matches!(
            old.check_case(&vals, &[], None, Some(&mut cache), &|| false),
            Some(Case::Excluded)
        ));
        assert_eq!(cache.clauses.len(), 1);
        ts.rel.new_or([q.lit(), input.lit()]);
        let next = Window::new(&ts);
        let out = next.at(gate, 1);
        assert_ne!(idx(out), vals.len() - 1);
        let mut fixed = vec![0; 2 * next.stride];
        set(&mut fixed, input.lit());
        let mut cnf = vec![];
        let mut needed = vec![false; fixed.len()];
        needed[idx(out)] = true;
        cache.strengthen(next.stride, &fixed, &needed, &mut cnf);
        assert_eq!(cnf, vec![vec![!out]]);
        for a in [-1, 0, 1] {
            for b in [-1, 0, 1] {
                fixed[idx(input.lit())] = a;
                fixed[idx(out)] = b;
                assert_eq!(cache.excludes(next.stride, &fixed), a == 1 && b == 1);
            }
        }
    }

    #[test]
    fn sample_conflicts_are_never_cached_as_unconditional_clauses() {
        let mut ts = Transys::new();
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(x, None, x.lit());
        ts.add_latch(y, None, y.lit());
        let both = ts.rel.new_and([x.lit(), y.lit()]);
        let window = Window::new(&ts);
        let mut vals = vec![0; 2 * window.stride];
        set(&mut vals, both);
        let mut cache = Refutations::default();
        let result = window.check_case(&vals, &[], Some(&[!x.lit()]), Some(&mut cache), &|| false);
        assert!(matches!(result, Some(Case::Possible(c)) if c == vec![!x.lit()]));
        assert!(cache.clauses.is_empty());
        assert!(matches!(
            window.check_case(&vals, &[], None, Some(&mut cache), &|| false),
            Some(Case::Possible(c)) if c.is_empty()
        ));
    }

    #[test]
    fn require_both_initial_steps_and_every_control_case() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(x, Some(Lit::FALSE), Lit::FALSE);
        ts.add_latch(y, Some(Lit::FALSE), x.lit());
        ts.bad.push(y.lit());
        assert_eq!(prove(&ts, || false), Some(0));
        assert_eq!(prove(&ts, || true), None);
        ts.init.insert(y, Lit::TRUE);
        assert_eq!(prove(&ts, || false), None);
        ts.init.insert(y, Lit::FALSE);
        ts.init.insert(x, Lit::TRUE);
        assert_eq!(prove(&ts, || false), None);
        ts.init.insert(x, Lit::FALSE);
        ts.next.insert(x, i.lit());
        assert_eq!(prove(&ts, || false), None);
    }

    #[test]
    fn fixed_input_guard_does_not_hide_an_error_at_step_two() {
        for polarity in [false, true] {
            let mut ts = Transys::new();
            let i = ts.new_var();
            ts.add_input(i);
            let x = ts.new_var();
            let y = ts.new_var();
            ts.add_latch(x, Some(Lit::FALSE), i.lit().not_if(polarity));
            ts.add_latch(y, Some(Lit::FALSE), x.lit());
            ts.bad.push(y.lit());
            // All clauses disappear under unit propagation. The guard
            // still has a feasible assignment yielding bad at step two.
            assert_eq!(prove(&ts, || false), None);
        }
    }

    #[test]
    fn restore_dropped_logic_before_excluding_a_case() {
        let mut ts = Transys::new();
        let i = ts.new_var();
        ts.add_input(i);
        let a1 = ts.new_var();
        let a2 = ts.new_var();
        ts.add_latch(a1, Some(Lit::FALSE), i.lit());
        ts.add_latch(a2, Some(Lit::FALSE), a1.lit());
        let mut block = vec![];
        for _ in 0..32 {
            let x = ts.new_var();
            ts.add_latch(x, Some(Lit::FALSE), x.lit());
            block.push(x.lit());
        }
        let mut a = block[0];
        for &l in block[2..].iter().cycle().take(90) {
            a = ts.rel.new_xor(a, l);
        }
        let both = ts.rel.new_and([a, block[1]]);
        let wrong = ts.rel.new_and([both, !a]);
        ts.bad.push(ts.rel.new_and([wrong, a2.lit()]));
        assert_eq!(prove(&ts, || false), Some(1));
        ts.bad[0] = ts.rel.new_and([!wrong, a2.lit()]);
        assert_eq!(prove(&ts, || false), None);
    }
}
