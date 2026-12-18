//! Check two-step induction or compute a backward closure. Abstract
//! large functions of a single word by dropping their defining clauses.
//! Each abstract model selects a case, not a concrete counterexample.
//! Restore definitions for the remaining cone before excluding a case.
mod backward;
mod cofactor;
mod packed;
mod projection;
mod ranges;
mod reuse;
mod shared;
mod table;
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

enum CaseRoots {
    Circuit(Vec<usize>),
    Folded(Vec<Lit>),
    Substituted(Vec<Lit>),
}

enum Case {
    Excluded,
    // Empty covers mean the entire row is a possible predecessor.
    Possible(Vec<Vec<Lit>>),
}

// A core excludes one combination of gate values in *every* predecessor
// query on this circuit. New targets append gates, changing the frame
// stride but never the old gate definitions or the latch transitions.
#[derive(Default)]
struct Refutations {
    solvers: reuse::Pool,
    ranges: Option<ranges::Ranges>,
    bounds_started: bool,
    tables: table::Tables,
    cofactors: Option<cofactor::Cofactors>,
    satisfied: std::collections::HashSet<Vec<Lit>>,
    shared: bool,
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

    fn record(
        &mut self,
        stride: usize,
        solver: &CaDiCaL,
        indices: &[usize],
        assumptions: &[Lit],
        residual: Option<&[Lit]>,
    ) {
        if let Some(roots) = residual {
            self.cofactors
                .as_mut()
                .unwrap()
                .record(solver, roots, assumptions);
            return;
        }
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
    fn strengthen(&self, stride: usize, fixed: &[i8], needed: &[u8], cnf: &mut Vec<Vec<Lit>>) {
        'core: for c in &self.clauses {
            let mut residual = Vec::new();
            for &(frame, l) in c {
                let i = frame * stride + idx(l);
                let x = Var::new(i).lit().not_if(!l.polarity());
                match value(fixed, x) {
                    -1 => (),
                    0 if needed[i] != 0 => residual.push(x),
                    _ => continue 'core,
                }
            }
            cnf.push(residual);
        }
    }
}

// A new SAT solver numbers a small part of this window for each case.
// Reuse the lookup table, clearing only entries that acquired a number.
// Never share SAT numbers between cases, even when a check returned early.
#[derive(Default)]
struct CaseMap {
    vars: Vec<Var>,
    touched: Vec<usize>,
    roots: Option<Vec<usize>>,
}

impl CaseMap {
    fn reset(&mut self, size: usize) {
        for i in self.touched.drain(..) {
            self.vars[i] = Var::CONST;
        }
        self.vars.resize(size, Var::CONST);
    }

    fn bind(&mut self, i: usize, v: Var) {
        self.vars[i] = v;
        self.touched.push(i);
    }
}

// Large arithmetic cones are mostly unset. Skip empty blocks while
// retaining ascending circuit order for the subsequent depth-first walk.
fn assigned(vals: &[i8]) -> Vec<usize> {
    let mut stack = vec![];
    for (k, block) in vals.chunks(64).enumerate() {
        if block == [0; 64] {
            continue;
        }
        for (j, &v) in block.iter().enumerate() {
            if v != 0 {
                stack.push(64 * k + j);
            }
        }
    }
    stack
}

// Only the error predicate grows during backward search. All earlier
// gates keep their dependencies, so classify each gate just once.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Cone {
    word: usize,
    size: u8,
    depth: u32,
}

impl Cone {
    fn deferred(self) -> bool {
        self.word != 0 && self.size > 160
    }
}

fn extend_cones(ts: &Transys, prefix: usize, cones: &mut Vec<Cone>) {
    let start = cones.len().max(1);
    cones.resize(ts.rel.num_var(), Cone::default());
    if start == 1 {
        for (j, &v) in word_latches(ts, prefix).iter().enumerate() {
            cones[usize::from(v)].word = 1 + j / 32;
        }
    }
    for i in start..cones.len() {
        let deps = ts.rel.dep(Var::new(i));
        let Some(&first) = deps.first() else { continue };
        let mut cone = Cone {
            word: cones[usize::from(first)].word,
            ..Cone::default()
        };
        for &d in deps {
            let child = cones[usize::from(d)];
            if child.word != cone.word {
                cone.word = 0;
            }
            cone.size = cone.size.saturating_add(child.size).saturating_add(1);
            if child.deferred() {
                cone.depth = cone.depth.max(child.depth);
            }
        }
        if cone.deferred() {
            cone.depth += 1;
        }
        cones[i] = cone;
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

    fn abstraction(
        &self,
        query: Query,
        cones: &mut Vec<Cone>,
        shared: bool,
    ) -> (Vec<Vec<Lit>>, Vec<Lit>) {
        let ts = self.ts;
        let n = self.stride;
        let mut refs = if matches!(query, Query::TwoSteps) {
            vec![0usize; n]
        } else {
            vec![]
        };
        let (prefix, offset) = match query {
            Query::Predecessors { region, input, .. } if !region.is_empty() => {
                (region.len(), input)
            }
            _ => (ts.latch.len() % 32, 0),
        };
        extend_cones(ts, prefix, cones);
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
        if shared {
            // Later backward targets can combine any of the control
            // predicates and state bits in either frame.
            let Query::Predecessors { predicates, .. } = query else {
                unreachable!()
            };
            for l in predicates
                .iter()
                .copied()
                .chain(ts.latch().map(|v| v.lit()))
            {
                for frame in 0..=1 {
                    needed[idx(self.at(l, frame))] = true;
                }
            }
        } else {
            cnf.insert(0, vec![bad]);
        }
        needed[idx(bad)] = true;
        for i in (1..needed.len()).rev() {
            if !needed[i] {
                continue;
            }
            let j = i % n;
            if cones[j].deferred() {
                continue;
            }
            let v = Var::new(j);
            for c in &ts.rel[v] {
                cnf.push(c.iter().map(|&l| self.at(l, i / n)).collect());
            }
            for &d in ts.rel.dep(v) {
                let m = idx(self.at(d.lit(), i / n));
                needed[m] = true;
                if !refs.is_empty() && i < n && cones[j].word == 0 && cones[m].word != 0 {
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
                    refs[j] >= 10 && (5..=160).contains(&cones[j].size)
                })
                .map(|v| v.lit())
                .collect(),
        };
        guards.extend(ts.input().skip(offset).take(32).map(|v| v.lit()));
        (cnf, guards)
    }

    // Values are either case assumptions or consequences of unit
    // propagation. A clause satisfied by these values needs no further
    // expansion. An omitted clause can only weaken the query.
    fn check_case(
        &self,
        vals: &[i8],
        groups: &[Cone],
        map: &mut CaseMap,
        sample: Option<&[Vec<Lit>]>,
        mut cache: Option<&mut Refutations>,
        stop: &impl Fn() -> bool,
    ) -> Option<Case> {
        if cache
            .as_ref()
            .is_some_and(|c| c.excludes(self.stride, vals))
        {
            return Some(Case::Excluded);
        }
        // If a relation is partial or too deep to fold, use the original
        // circuit boundary and its separate refutation cache.
        let stack = map.roots.take().unwrap_or_else(|| assigned(vals));
        let roots = if let Some(c) = cache.as_deref_mut()
            && let Some(cofactors) = c.cofactors.as_mut()
            && let Some(raw) = cofactors.roots(self, vals, groups, &stack)
        {
            if cofactors.excludes(&raw) {
                return Some(Case::Excluded);
            }
            if c.bounds_started
                && sample.is_some()
                && c.tables.refutes(self, groups, &raw, cofactors, map)
            {
                return Some(Case::Excluded);
            }
            if c.shared
                && c.ranges.is_none()
                && let Some(mut reduced) = cofactors.substitute_inputs(self, groups, &raw)
            {
                if cofactors.excludes(&reduced)
                    || c.tables.refutes(self, groups, &reduced, cofactors, map)
                {
                    return Some(Case::Excluded);
                }
                // Substituting a selector can expose a new pair of
                // complementary clauses. Try one more simultaneous pass
                // after checking the first result against cached cores.
                if let Some(next) = cofactors.substitute_inputs(self, groups, &reduced)
                    && next.len() < reduced.len()
                {
                    if cofactors.excludes(&next)
                        || c.tables.refutes(self, groups, &next, cofactors, map)
                    {
                        return Some(Case::Excluded);
                    }
                    reduced = next;
                }
                let parts = cofactors.components(&reduced, groups);
                let mut result = None;
                if let Some(parts) = parts {
                    let mut complete = true;
                    for part in parts {
                        if stop() {
                            return None;
                        }
                        if c.satisfied.contains(&part) {
                            continue;
                        }
                        // A conflict in any subset refutes the branch. A
                        // satisfiable subset only lets us skip that probe
                        // later, never exclude a predecessor.
                        match self.solve_case(
                            vals,
                            groups,
                            map,
                            None,
                            Some(c),
                            stop,
                            CaseRoots::Substituted(part.clone()),
                        ) {
                            Some(Case::Excluded) => return Some(Case::Excluded),
                            Some(Case::Possible(_)) => {
                                if c.satisfied.len() < 4096 {
                                    c.satisfied.insert(part);
                                }
                            }
                            None => complete = false,
                        }
                    }
                    if complete {
                        result = Some(Case::Possible(vec![]));
                    }
                }
                if result.is_none() {
                    result = self.solve_case(
                        vals,
                        groups,
                        map,
                        None,
                        Some(c),
                        stop,
                        CaseRoots::Substituted(reduced),
                    );
                }
                // Only the unchanged formula can select sample bits for
                // the proof. Without samples, including the entire row
                // already covers every possible concrete predecessor.
                if matches!(result, Some(Case::Excluded)) || (sample.is_none() && result.is_some())
                {
                    return result;
                }
                if stop() {
                    return None;
                }
            }
            CaseRoots::Folded(raw)
        } else {
            CaseRoots::Circuit(stack)
        };
        self.solve_case(vals, groups, map, sample, cache, stop, roots)
    }

    fn solve_case(
        &self,
        vals: &[i8],
        groups: &[Cone],
        map: &mut CaseMap,
        sample: Option<&[Vec<Lit>]>,
        mut cache: Option<&mut Refutations>,
        stop: &impl Fn() -> bool,
        roots: CaseRoots,
    ) -> Option<Case> {
        let probe = matches!(roots, CaseRoots::Substituted(_));
        let (mut stack, residual) = match roots {
            CaseRoots::Circuit(stack) => (stack, None),
            CaseRoots::Folded(r) | CaseRoots::Substituted(r) => (vec![], Some(r)),
        };

        let mut indices = vec![];
        let mut boundary = vec![];
        // Keep an independent solver for the branch. A single expensive
        // word can also be checked against a previously expanded circuit.
        let mut solver = if cache.as_ref().is_some_and(|c| c.shared) {
            CaDiCaL::focused()
        } else if cache.is_some() {
            CaDiCaL::without_inprocessing()
        } else {
            CaDiCaL::new()
        };
        solver.new_var_to(Var::CONST);
        solver.add_clause(&[Lit::TRUE]);
        // SAT variable zero is already reserved for the constant. Every
        // circuit variable gets a fresh positive index, so zero can mark
        // unseen entries in this per-case table.
        let ranges = cache.as_ref().is_some_and(|c| c.ranges.is_some());
        let cacheable = cache.is_some();
        let (mut folded, mut tables, mut solvers) = match (cache.as_deref_mut(), &residual) {
            (Some(c), Some(_)) => (
                c.cofactors.as_mut(),
                Some(&mut c.tables),
                Some(&mut c.solvers),
            ),
            _ => (None, None, None),
        };
        let is_folded = folded.is_some();
        if let (Some(c), Some(roots)) = (folded.as_deref(), &residual) {
            map.reset(c.size());
            boundary.extend(
                roots
                    .iter()
                    .map(|&l| map.symbol(l, &mut solver, &mut stack)),
            );
        } else {
            map.reset(vals.len());
        }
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
        // Count only explicit demands on word leaves. A word with most
        // bits fixed is a cheap place to look for a conflict. The order
        // never discharges a case, even if a word is misidentified.
        let mut fixed = vec![0usize; n];
        if probe
            && n > 2
            && let Some(roots) = &residual
        {
            for &l in roots {
                if let Some(c) = groups.get(idx(l))
                    && c.word != 0
                    && self.ts.rel[l.var()].is_empty()
                    && let Some(count) = fixed.get_mut(c.word)
                {
                    *count += 1;
                }
            }
        }
        let mut order = vec![];
        let mut stalled = false;
        loop {
            while let Some(i) = stack.pop() {
                let g = groups.get(i).filter(|c| c.deferred()).map_or(0, |c| c.word);
                if !open[g] {
                    queues[g].push(i);
                    continue;
                }
                steps += 1;
                if ranges && sample.is_none() && steps > 8_000 {
                    // No observed state to preserve. The entire control row
                    // becomes an obligation, including every action.
                    return Some(Case::Possible(vec![]));
                }
                if steps % 4096 == 0 && stop() {
                    return None;
                }
                if let Some(c) = folded.as_deref() {
                    c.expand(i, self, map, &mut solver, &mut stack, &mut clause);
                    continue;
                }
                let v = Var::new(i % self.stride);
                'clause: for c in &self.ts.rel[v] {
                    clause.clear();
                    for &l in c {
                        let a = self.at(l, i / self.stride);
                        match value(vals, a) {
                            1 => continue 'clause,
                            b if b == 0 || cacheable => clause.push(a),
                            _ => (),
                        }
                    }
                    for l in &mut clause {
                        let j = idx(*l);
                        if map.vars[j].is_constant() {
                            let v = solver.new_var();
                            map.bind(j, v);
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
                        *l = map.vars[j].lit().not_if(!l.polarity());
                    }
                    solver.add_clause(&clause);
                }
            }
            let Some((_, _, _, group)) = queues
                .iter()
                .enumerate()
                .filter(|(_, q)| !q.is_empty())
                .map(|(g, q)| {
                    // Similar numbers of outputs can hide very different
                    // arithmetic costs. Compare depths by powers of two.
                    let depth = q.iter().map(|&i| groups[i].depth).max().unwrap();
                    (fixed[g] <= 16, depth.ilog2(), q.len(), g)
                })
                .min()
            else {
                break;
            };
            if previous.is_some_and(|last| solver.num_var() > last + 500) {
                let limit = match (ranges, sample.is_some()) {
                    (false, _) => 2000,
                    (true, false) => 250,
                    (true, true) => 1000,
                };
                let result = solver.solve_limited(&boundary, limit);
                stalled |= result.is_none();
                if result == Some(false) {
                    if let Some(c) = cache.as_mut() {
                        c.record(
                            self.stride,
                            &solver,
                            &indices,
                            &boundary,
                            residual.as_deref(),
                        );
                    }
                    return Some(Case::Excluded);
                }
                previous = Some(solver.num_var());
            }
            previous.get_or_insert(0);
            if ranges && group > 0 {
                let depth = queues[group].iter().map(|&i| groups[i].depth).max()?;
                order.push((depth, group - 1));
            }
            open[group] = true;
            let queued = std::mem::take(&mut queues[group]);
            // For range proofs, preserve the conflict search on small
            // queries: it also supplies constraints for interval projection.
            if (probe || (ranges && sample.is_some() && queued.len() >= 512))
                && let (Some(tables), Some(roots)) = (tables.as_deref_mut(), &residual)
                && tables
                    .apply(self, groups, roots, &queued, map, &mut solver)
                    .is_some()
            {
                continue;
            }
            // Only the first and sole deferred word of an input-substituted
            // probe is eligible. No table or sample clauses enter the pool.
            if probe
                && open.iter().filter(|&&v| v).count() == 2
                && queues.iter().all(Vec::is_empty)
                && let (Some(pool), Some(c), Some(roots)) =
                    (solvers.as_deref_mut(), folded.as_deref_mut(), &residual)
                && let Some(answer) = pool.query(self, c, roots, &queued, map.touched.len())
            {
                return Some(answer);
            }
            stack = queued;
        }
        let limit = match (ranges, sample.is_some()) {
            (false, _) => 100_000,
            (true, false) => 450,
            (true, true) => 1200,
        };
        // If even the partial query stalled, opening a second deep word
        // can make another full SAT budget expensive. Try projecting a
        // bounded word before installing the range comparators. Keep the
        // initial whole-row queries unchanged so they learn reusable cores.
        let limit = if probe { 3000 } else { limit };
        let early = cache.as_ref().and_then(|c| {
            (stalled
                && c.bounds_started
                && sample.is_some()
                && solver.num_var() <= 16_384
                && order.len() == 2
                && order.iter().any(|&(depth, _)| depth >= 1536))
            .then_some(c.ranges.as_ref()?)
        });
        let first = if early.is_some() { 128 } else { limit };
        let mut result = solver.solve_limited(&boundary, first);
        if result.is_none()
            && let Some(intervals) = early
        {
            if stop() {
                return None;
            }
            // Projection only refutes under a bound. The caller must
            // enqueue its violation, never cache an unconditional conflict.
            if let Some(case) =
                intervals.project(&mut solver, &boundary, vals, map, &mut order, stop)
            {
                return Some(case);
            }
            if stop() {
                return None;
            }
            result = solver.solve_limited(&boundary, limit - first);
        }
        if result.is_none() && !ranges {
            return None;
        }
        if result == Some(false) {
            if let Some(c) = cache {
                c.record(
                    self.stride,
                    &solver,
                    &indices,
                    &boundary,
                    residual.as_deref(),
                );
            }
            return Some(Case::Excluded);
        }
        let Some(sample) = sample else {
            return Some(Case::Possible(vec![]));
        };
        if let Some(ranges) = cache.as_ref().and_then(|c| c.ranges.as_ref()) {
            return ranges.refute(&mut solver, &boundary, vals, map, order, stop);
        }
        // Sample assumptions must never enter the unconditional cache.
        let base = boundary.len();
        backward::cover_samples(sample, |bits, can_split| {
            if stop() {
                return None;
            }
            boundary.truncate(base);
            let mut original = vec![];
            for &l in bits {
                // Folded formulas already substituted the fixed values.
                // Query only state variables still present in those formulas.
                let fixed = if is_folded { 0 } else { value(vals, l) };
                match fixed {
                    -1 => return Some(vec![l]),
                    0 => {
                        let x = map.vars[idx(l)];
                        if !x.is_constant() {
                            boundary.push(x.lit().not_if(!l.polarity()));
                            original.push(l);
                        }
                    }
                    _ => (),
                }
            }
            let limit = if can_split { 5_000 } else { 100_000 };
            if solver.solve_limited(&boundary, limit) != Some(false) {
                return Some(vec![]);
            }
            let core: Vec<_> = original
                .into_iter()
                .zip(&boundary[base..])
                .filter_map(|(l, &a)| solver.unsat_has(a).then_some(l))
                .collect();
            (!core.is_empty()).then_some(core)
        })
        .map(Case::Possible)
    }

    fn base(&self, frames: usize, stop: &impl Fn() -> bool) -> Option<()> {
        let mut vals = vec![0; frames * self.stride];
        set(&mut vals, Lit::TRUE);
        for v in self.ts.latch() {
            if let Some(init) = self.ts.init(v) {
                set(&mut vals, v.lit().not_if(!init.try_constant()?));
            }
        }
        let mut map = CaseMap::default();
        for k in 0..frames {
            let bad = self.at(self.ts.bad[0], k);
            if value(&vals, bad) < 0 {
                continue;
            }
            let old = vals[idx(bad)];
            set(&mut vals, bad);
            if !matches!(
                self.check_case(&vals, &[], &mut map, None, None, stop)?,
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

// A gate forced by its own inputs needs no further justification. Keep
// decisions and backward implications as starting points for check_case.
// Omitting a definition can only weaken the SAT query. All assignments
// still participate in simplifying clauses and in the boundary assumptions.
fn propagate(cnf: &[Vec<Lit>], vals: &mut [i8]) -> Option<Vec<usize>> {
    let mut roots = vec![];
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
            let l = unit?;
            if c.len() == 1 || c.last() != Some(&l) {
                roots.push(idx(l));
            }
            set(vals, l);
            changed = true;
        }
        if !changed {
            break;
        }
    }
    Some(roots)
}

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<usize> {
    if ts.bad.len() != 1 || stop() {
        return None;
    }
    let window = Window::new(ts);

    let n = enumerate(
        &window,
        Query::TwoSteps,
        &mut vec![],
        &stop,
        &mut Refutations::default(),
        |vals, groups, map, _| {
            matches!(
                window.check_case(vals, groups, map, None, None, &stop)?,
                Case::Excluded
            )
            .then_some(usize::MAX)
        },
    )?;
    window.base(2, &stop)?;
    Some(n)
}

// Definitions arrive in reverse topological order, with their output
// literal last. If a consumer needs x true, only definitions containing
// !x can constrain that choice. Keep both directions for guard variables,
// and every unsatisfied clause for gates already fixed by propagation.
// Two-step queries retain their original bidirectional propagation.
fn trim(
    cnf: &mut Vec<Vec<Lit>>,
    fixed: &[i8],
    guards: &[Lit],
    project: bool,
) -> (Vec<u8>, Vec<usize>) {
    let sign = |l: Lit| 1u8 << usize::from(l.polarity());
    let mut needed = vec![0; fixed.len()];
    for &g in guards {
        needed[idx(g)] = 3;
    }
    let mut outputs = vec![];
    cnf.retain_mut(|c| {
        let out = *c.last().unwrap();
        let i = idx(out);
        if fixed[i] == 0 && needed[i] & sign(!out) == 0 {
            return false;
        }
        if c.iter().any(|&l| value(fixed, l) > 0) {
            return false;
        }
        // Do not count the defining literal itself as a consumer.
        for &l in &c[..c.len() - 1] {
            if value(fixed, l) == 0 {
                needed[idx(l)] |= if project { sign(l) } else { 3 };
            }
        }
        if project {
            outputs.push(i);
        }
        c.retain(|&l| value(fixed, l) == 0);
        true
    });
    (needed, outputs)
}

// Each case must be refuted or covered by a new backward obligation.
// Returning a shorter prefix blocks all assignments sharing that prefix.
fn enumerate(
    window: &Window,
    query: Query,
    cones: &mut Vec<Cone>,
    stop: &impl Fn() -> bool,
    cache: &mut Refutations,
    mut cover: impl FnMut(&[i8], &[Cone], &mut CaseMap, &mut Refutations) -> Option<usize>,
) -> Option<usize> {
    let (mut cnf, guards) = window.abstraction(query, cones, false);
    let groups: &[Cone] = match query {
        Query::TwoSteps => &[],
        Query::Predecessors { .. } => cones,
    };
    // Reuse unit consequences common to all branches. Keep the original
    // variables for expanding gates, even when a clause is now satisfied.
    let mut fixed = vec![0; (query.depth() + 1) * window.stride];
    let Some(roots) = propagate(&cnf, &mut fixed) else {
        return Some(0);
    };

    let (needed, outputs) = trim(&mut cnf, &fixed, &guards, !groups.is_empty());
    cache.strengthen(window.stride, &fixed, &needed, &mut cnf);
    drop(needed);

    let mut solver = CaDiCaL::new();
    solver.new_var_to(Var::CONST);
    let mut map = vec![Var::CONST; fixed.len()];
    let mut original = vec![0];
    let mut remap = |l: Lit, s: &mut CaDiCaL| {
        let entry = &mut map[idx(l)];
        if entry.is_constant() {
            original.push(idx(l));
            *entry = s.new_var();
        }
        entry.lit().not_if(!l.polarity())
    };
    // Two-step cases still propagate on the original clauses. Predecessor
    // cases use Units instead, so rename their clauses in place.
    let mut outer = if groups.is_empty() {
        let mut clause = vec![];
        for c in &cnf {
            clause.clear();
            clause.extend(c.iter().map(|&l| remap(l, &mut solver)));
            solver.add_clause(&clause);
        }
        vec![]
    } else {
        std::mem::take(&mut cnf)
    };
    for l in outer.iter_mut().flatten() {
        *l = remap(*l, &mut solver);
    }
    let mut split: Vec<_> = guards.iter().map(|&l| remap(l, &mut solver)).collect();
    drop(map);
    let mut units = (!outer.is_empty()).then(|| units::Units::new(&outer, original, outputs));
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
    let mut case_map = CaseMap::default();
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
            let mut starts = roots.clone();
            u.apply(&choices, &mut vals, &mut starts)?;
            starts.sort_unstable();
            starts.dedup();
            case_map.roots = Some(starts);
        } else {
            propagate(&cnf, &mut vals)?;
        }
        block.truncate(cover(&vals, groups, &mut case_map, cache)?);
        solver.add_clause(&block);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_sided_consumers_keep_only_the_required_implication() {
        let [a, b, x, y] = [1, 2, 3, 4].map(|i| Var::new(i).lit());
        // y = !x & b, x = a & b. Fixing y false leaves only a positive use of x.
        let mut cnf = vec![
            vec![x, !b, y],
            vec![!x, !y],
            vec![b, !y],
            vec![!a, !b, x],
            vec![a, !x],
            vec![b, !x],
        ];
        let mut fixed = vec![0; 5];
        set(&mut fixed, !y);
        let (_, outputs) = trim(&mut cnf, &fixed, &[], true);
        assert_eq!(cnf, vec![vec![x, !b], vec![a, !x], vec![b, !x]]);
        assert_eq!(outputs, vec![4, 3, 3]);
    }

    #[test]
    fn trimming_preserves_guard_projections_of_small_circuits() {
        let mut seed = 57_u32;
        let mut pick = |n| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize % n
        };
        for trial in 0..256 {
            let mut original = vec![];
            for i in (4..=8).rev() {
                let [a, b] = [0; 2].map(|_| Var::new(1 + pick(i - 1)).lit().not_if(pick(2) == 0));
                let out = Var::new(i).lit().not_if(pick(2) == 0);
                original.extend([vec![!a, !b, out], vec![a, !out], vec![b, !out]]);
            }
            let guards = [0; 3].map(|_| Var::new(1 + pick(8)).lit().not_if(pick(2) == 0));
            let mut fixed = vec![0; 9];
            set(&mut fixed, Var::new(8).lit().not_if(pick(2) == 0));
            set(&mut fixed, Var::new(1 + pick(7)).lit().not_if(pick(2) == 0));
            let projection = |cnf: &[Vec<Lit>]| {
                let mut possible = [false; 8];
                for assignment in 0..256usize {
                    let bit = |i: usize| assignment & (1 << (i - 1)) != 0;
                    let holds = |l: Lit| bit(idx(l)) == l.polarity();
                    if (1..=8).all(|i| fixed[i] == 0 || bit(i) == (fixed[i] > 0))
                        && cnf.iter().all(|c| c.iter().copied().any(holds))
                    {
                        let code = guards.iter().fold(0, |n, &g| 2 * n + usize::from(holds(g)));
                        possible[code] = true;
                    }
                }
                possible
            };
            for project in [false, true] {
                let mut cnf = original.clone();
                trim(&mut cnf, &fixed, &guards, project);
                assert_eq!(projection(&cnf), projection(&original), "trial {trial}");
            }
        }
    }

    #[test]
    fn appended_targets_preserve_word_boundaries_and_depths() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        for _ in 0..65 {
            let v = ts.new_var();
            ts.add_latch(v, Some(Lit::FALSE), v.lit());
        }
        let a = ts.latch[1].lit();
        let b = ts.latch[32].lit();
        let other = ts.latch[33].lit();
        let mut chain = a;
        for _ in 0..80 {
            chain = ts.rel.new_xor(chain, b);
        }
        let mut cones = vec![];
        extend_cones(&ts, 1, &mut cones);
        assert_eq!(cones[idx(chain)].size, 160);
        assert!(!cones[idx(chain)].deferred());

        for depth in 1..=100 {
            chain = ts.rel.new_xor(chain, a);
            extend_cones(&ts, 1, &mut cones);
            assert!(cones[idx(chain)].deferred());
            assert_eq!(cones[idx(chain)].depth, depth);
        }
        let mixed = ts.rel.new_and([chain, other]);
        let external = ts.rel.new_and([chain, input.lit()]);
        let control = ts.rel.new_and([chain, ts.latch[0].lit()]);
        extend_cones(&ts, 1, &mut cones);
        assert_eq!(cones[idx(chain)].word, 1);
        assert_eq!(cones[idx(other)].word, 2);
        for l in [mixed, external, control] {
            assert_eq!(cones[idx(l)].word, 0);
            assert!(!cones[idx(l)].deferred());
        }
        let mut fresh = vec![];
        extend_cones(&ts, 1, &mut fresh);
        assert_eq!(cones, fresh);
    }

    #[test]
    fn most_bits_fixed_can_refute_a_branch_before_opening_a_shallower_word() {
        let mut ts = Transys::new();
        for _ in 0..64 {
            let v = ts.new_var();
            ts.add_latch(v, None, v.lit());
        }
        let mut chain = |start: usize, len: usize| {
            let mut x = ts.latch[start].lit();
            for _ in 0..len {
                x = ts.rel.new_xor(x, ts.latch[start + 1].lit());
            }
            x
        };
        // An even number of XORs leaves the first bit unchanged.
        let shallow = chain(0, 82);
        let deep = chain(32, 600);
        let mut groups = vec![];
        extend_cones(&ts, 0, &mut groups);
        let window = Window::new(&ts);
        let mut map = CaseMap::default();
        let mut cache = Refutations {
            shared: true,
            cofactors: Some(cofactor::Cofactors::new(window.stride)),
            ..Default::default()
        };
        for (count, demand, conflict, opened) in [
            (16, deep, true, true),
            (17, deep, true, false),
            (17, !deep, false, true),
        ] {
            let mut roots: Vec<_> = ts.latch[32..32 + count].iter().map(|v| !v.lit()).collect();
            roots.extend([shallow, demand]);
            let result = window
                .solve_case(
                    &[],
                    &groups,
                    &mut map,
                    None,
                    Some(&mut cache),
                    &|| false,
                    CaseRoots::Substituted(roots),
                )
                .unwrap();
            assert_eq!(matches!(result, Case::Excluded), conflict);
            assert_eq!(!map.vars[usize::from(ts.latch[0])].is_constant(), opened);
        }
    }

    #[test]
    fn sparse_roots_keep_index_order_and_the_last_partial_block() {
        for size in [0, 1, 63, 64, 65, 127, 128, 129, 301] {
            let mut values = vec![0; size];
            assert!(assigned(&values).is_empty());
            for (i, v) in values.iter_mut().enumerate() {
                if i % 3 == 0 && !(64..128).contains(&i) || i + 1 == size {
                    *v = if i % 2 == 0 { 1 } else { -1 };
                }
            }
            let expected = (0..size).filter(|&i| values[i] != 0).collect::<Vec<_>>();
            assert_eq!(assigned(&values), expected);
        }
    }

    #[test]
    fn case_numbers_do_not_leak_between_solvers() {
        let mut map = CaseMap::default();
        for size in [200, 10, 10, 200] {
            map.reset(size);
            assert!(map.vars.iter().all(|v| v.is_constant()));
            map.bind(size - 1, Var::new(1));
            map.bind(3, Var::new(2));
            assert_eq!(map.vars[3], Var::new(2));
        }
    }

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
            old.check_case(
                &vals,
                &[],
                &mut CaseMap::default(),
                None,
                Some(&mut cache),
                &|| false
            ),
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
        let mut needed = vec![0; fixed.len()];
        needed[idx(out)] = 3;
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
        for cofactors in [None, Some(cofactor::Cofactors::new(window.stride))] {
            let mut cache = Refutations {
                cofactors,
                ..Default::default()
            };
            let mut map = CaseMap::default();
            let result = window.check_case(
                &vals,
                &[],
                &mut map,
                Some(&[vec![!x.lit()]]),
                Some(&mut cache),
                &|| false,
            );
            assert!(matches!(result, Some(Case::Possible(c)) if c == vec![vec![!x.lit()]]));
            assert!(cache.clauses.is_empty());
            assert!(matches!(
                window.check_case(&vals, &[], &mut map, None, Some(&mut cache), &|| false),
                Some(Case::Possible(c)) if c.is_empty()
            ));
        }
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
