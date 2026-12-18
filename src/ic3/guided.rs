//! Follow candidate transitions through large relational circuits.
//! A guessed validity bit drives backward unit propagation. Forward
//! evaluation visits only the gates needed by those clauses. Incomplete
//! assignments are guesses and must pass a full independent replay.
mod batch;
mod burst;
mod partition;
mod slice;
use super::{IC3, IC3Config, cycle, search::TraceSearch};
use crate::{
    BlCex, BlProof, Engine, EngineBase, McBlCertificate, McCertificate, McResult, MpMcResult,
    transys::{Transys, TransysIf, unroll::TransysUnroll},
    ui::UiRenderer,
};
use derive_more::{Deref, DerefMut};
use giputils::hash::GHashSet;
use logicrs::{Lit, LitVec, VarSymbols, satif::Satif};
pub(super) use slice::verify_step;
use std::collections::VecDeque;
use std::time::Instant;

fn idx(l: Lit) -> usize {
    usize::from(l.var())
}

struct Prop<'a> {
    ts: &'a Transys,
    val: Vec<i8>,
    changed: Vec<usize>,
    unknown: Vec<usize>,
    pending: Vec<Lit>,
}
impl<'a> Prop<'a> {
    fn new(ts: &'a Transys) -> Self {
        let mut p = Prop {
            ts,
            val: vec![0; ts.rel.num_var()],
            changed: vec![],
            unknown: vec![],
            pending: vec![],
        };
        p.val[0] = -1;
        p
    }

    fn get(&self, l: Lit) -> i8 {
        let v = self.val[idx(l)];
        if v == 2 {
            0
        } else if l.polarity() {
            v
        } else {
            -v
        }
    }
    fn set(&mut self, l: Lit) {
        self.val[idx(l)] = if l.polarity() { 1 } else { -1 };
        self.changed.push(idx(l));
    }
    // 0 means unvisited and 2 means unresolved in this pass.
    fn eval(&mut self, l: Lit, depth: usize) -> i8 {
        if depth > if cfg!(debug_assertions) { 256 } else { 3072 } {
            return 0;
        }
        if self.val[idx(l)] != 0 {
            return self.get(l);
        }
        let cls = &self.ts.rel[l.var()];
        if cls.is_empty() {
            return 0;
        }

        'cl: for c in cls {
            let (&out, args) = c.as_slice().split_last().unwrap();
            if !out.polarity() {
                continue;
            }
            let mut unresolved = false;
            for &x in args {
                match self.eval(x, depth + 1) {
                    1 => continue 'cl,
                    0 => unresolved = true,
                    _ => (),
                }
            }
            if !unresolved {
                self.set(out);
                return self.get(l);
            }
        }
        'cl: for c in cls {
            let (&out, args) = c.as_slice().split_last().unwrap();
            if out.polarity() {
                continue;
            }
            for &x in args {
                if self.eval(x, depth + 1) >= 0 {
                    continue 'cl;
                }
            }
            self.set(out);
            return self.get(l);
        }
        self.val[idx(l)] = 2;
        self.unknown.push(idx(l));
        0
    }
    fn force(&mut self, l: Lit) -> bool {
        if self.get(l) != 0 {
            return self.get(l) > 0;
        }
        self.set(l);
        self.pending.push(l);
        true
    }
    // Revisit unresolved clauses after new units are learned. Reaching
    // the pass limit only ends propagation, never establishes a model.
    fn propagate(&mut self) -> bool {
        for _ in 0..24 {
            let prev = self.changed.len();
            let mut next = vec![];

            while let Some(v) = self.pending.pop() {
                let mut unresolved = false;
                'cl: for c in &self.ts.rel[v.var()] {
                    let (&out, args) = c.as_slice().split_last().unwrap();
                    if out == v {
                        continue;
                    }
                    if args.len() == 1 {
                        if !self.force(args[0]) {
                            return false;
                        }
                        continue;
                    }
                    let mut unit = None;
                    for &x in args {
                        match self.eval(x, 0) {
                            1 => continue 'cl,
                            0 => {
                                if unit.is_some() {
                                    unresolved = true;
                                    continue 'cl;
                                }
                                unit = Some(x);
                            }
                            _ => (),
                        }
                    }
                    if let Some(u) = unit {
                        if !self.force(u) {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
                if unresolved {
                    next.push(v);
                }
            }
            for i in self.unknown.drain(..) {
                if self.val[i] == 2 {
                    self.val[i] = 0;
                }
            }
            self.pending = next;
            if self.pending.is_empty() || self.changed.len() == prev {
                break;
            }
        }
        true
    }
    fn reset(&mut self) {
        self.rewind(0, &[]);
    }

    fn rewind(&mut self, start: usize, pending: &[Lit]) {
        for i in self.unknown.drain(..) {
            self.val[i] = 0;
        }
        for i in self.changed.drain(start..) {
            self.val[i] = 0;
        }
        self.pending.clear();
        self.pending.extend_from_slice(pending);
    }
}

// A candidate path through a relational circuit. Only replay can confirm
// a transition because propagation may leave auxiliary inputs unresolved.
pub(super) struct Proposals<'a>(Prop<'a>);

impl<'a> Proposals<'a> {
    pub(super) fn new(ts: &'a Transys) -> Self {
        Self(Prop::new(ts))
    }

    pub(super) fn step(
        &mut self,
        assignments: &[Lit],
        successor_units: &[Lit],
    ) -> Option<(LitVec, Vec<u64>)> {
        let p = &mut self.0;
        let ts = p.ts;
        p.reset();
        for &l in assignments {
            p.set(l);
        }
        if !ts
            .constraint()
            .chain(successor_units.iter().copied())
            .all(|l| p.force(l))
            || !p.propagate()
        {
            return None;
        }
        // Leave unresolved bits at zero. An incomplete successor is only
        // a key for finding a possible loop, never a proof of reachability.
        let state = ts
            .latch()
            .map(|v| v.lit().not_if(p.eval(ts.next(v.lit()), 0) <= 0))
            .collect();
        let input = ts.input().map(|v| u64::from(p.get(v.lit()) > 0)).collect();
        Some((state, input))
    }
}

struct Node {
    state: LitVec,
    input: LitVec,
    parent: usize,
}

fn validate(ts: &Transys, nodes: &[Node], mut id: usize) -> Option<BlCex> {
    let mut order = vec![id];
    while id != 0 {
        id = nodes[id].parent;
        order.push(id);
    }
    order.reverse();
    let mut trace = BlCex::new();
    for (k, &i) in order.iter().enumerate() {
        trace.state.push(nodes[i].state.clone());
        trace.input.push(match order.get(k + 1) {
            Some(&child) => nodes[child].input.clone(),
            None => ts.input().map(|v| !v.lit()).collect(),
        });
    }
    if trace.replay_complete(ts, true) == Some(0) {
        return Some(trace);
    }
    // Complete any don't-care inputs with a single shared SAT instance.
    let mut solver = cadical::CaDiCaL::new();
    ts.load_trans(&mut solver, true);
    for (k, state) in trace.state.iter().enumerate() {
        let mut a = state.clone();
        if let Some(next) = trace.state.get(k + 1) {
            a.extend(ts.lits_next(next));
        } else {
            a.push(ts.bad[0]);
        }
        if !solver.solve_limited(&a, 2000)? {
            return None;
        }
        trace.input[k] = ts
            .input()
            .map(|v| solver.sat_value_lit(v))
            .collect::<Option<_>>()?;
    }
    (trace.replay_complete(ts, true) == Some(0)).then_some(trace)
}

fn explore(ts: &Transys, valid: Lit, interrupted: impl Fn() -> bool) -> Option<BlCex> {
    explore_word(ts, valid, 1, 0, None, interrupted)
}

// Some compositions use the first word to enter one of two programs.
// Test both choices, then look for a different word which determines
// all register drivers on the first loop iteration.
fn dispatch(ts: &Transys, valid: Lit, stop: impl Fn() -> bool) -> Option<BlCex> {
    let (start, offset) = loop_word(ts, valid, &stop)?;
    explore_word(ts, valid, start, offset, None, stop)
}

fn loop_word(ts: &Transys, valid: Lit, stop: impl Fn() -> bool) -> Option<(u32, usize)> {
    if ts.input.len() < 64 || stop() {
        return None;
    }
    let mut p = Prop::new(ts);
    let mut step = |state: &LitVec, offset: usize, x: u32| -> Option<(LitVec, usize)> {
        p.reset();
        for &l in state.iter() {
            p.set(l);
        }
        for (i, v) in ts.input[offset..offset + 32].iter().enumerate() {
            p.set(v.lit().not_if(x & (1 << (31 - i)) == 0));
        }
        if !p.force(valid) || !p.propagate() {
            return None;
        }
        let mut missing = 0;
        let next = ts
            .latch()
            .map(|v| {
                let a = p.get(ts.next(v.lit()));
                missing += usize::from(a == 0);
                v.lit().not_if(a <= 0)
            })
            .collect();
        Some((next, missing))
    };
    let initial = ts
        .latch()
        .map(|v| {
            v.lit()
                .not_if(!ts.init(v).and_then(|l| l.try_constant()).unwrap_or(false))
        })
        .collect();
    let (entry, _) = step(&initial, 0, 1)?;
    let (left, _) = step(&entry, 0, 1)?;
    let (right, _) = step(&entry, 0, 0)?;
    if left.iter().take(8).eq(right.iter().take(8)) {
        return None;
    }
    for (start, state) in [(1, left), (0, right)] {
        for offset in (32..=ts.input.len() - 32).step_by(32).take(32) {
            if stop() {
                return None;
            }
            if step(&state, offset, 1).is_some_and(|(_, unknown)| unknown == 0)
                && step(&state, offset, 2).is_some_and(|(_, unknown)| unknown == 0)
            {
                log::debug!("IC3 selected loop input word {}", offset / 32);
                return Some((start, offset));
            }
        }
    }
    None
}

fn explore_word(
    ts: &Transys,
    valid: Lit,
    start_word: u32,
    offset: usize,
    mut samples: Option<&mut partition::Samples>,
    interrupted: impl Fn() -> bool,
) -> Option<BlCex> {
    let mut p = Prop::new(ts);
    let initial: LitVec = ts
        .latch()
        .map(|v| {
            v.lit()
                .not_if(!ts.init(v).and_then(|l| l.try_constant()).unwrap_or(false))
        })
        .collect();
    let mut nodes = vec![Node {
        state: initial,
        parent: 0,
        input: LitVec::new(),
    }];
    let mut property = Prop::new(ts);
    let mut queue = VecDeque::from([(0, 0)]);
    let mut seen = GHashSet::new();
    // Spend the first two steps entering the loop, then branch on
    // small positive values for the selected input word. Unassigned bits
    // default to zero. No inferred value is passed on to IC3.
    let mut batch = None;
    let mut budget = if offset == 0 { 2048 } else { 4096 };
    while let Some((parent, depth)) = queue.pop_front() {
        if depth > 24 {
            return None;
        }
        if interrupted() || budget == 0 {
            return None;
        }
        // All candidate words share the high 29 bits. Propagate those
        // and the parent state once. Each child revisits only the pending
        // clauses and rolls back its own assignments before the next try.
        p.reset();
        for &l in nodes[parent].state.iter() {
            p.set(l);
        }
        // Sample predicates only depend on registers. Skip states beyond
        // the representative limit before loading their batch results.
        if depth >= 2
            && let Some(rows) = samples.as_mut()
            && !rows.observe(&mut p, &nodes[parent].state)
        {
            continue;
        }
        if ts.rel.num_var() >= 250_000 && (batch.is_some() || queue.len() >= 15) {
            batch
                .get_or_insert_with(|| batch::Batch::new(ts))
                .seed(&mut p, &nodes, parent);
        }
        let word = if depth < 2 { 0 } else { offset };
        for v in ts.input().skip(word).take(29) {
            p.set(!v.lit());
        }
        if !p.force(valid) || !p.propagate() {
            continue;
        }
        let start = p.changed.len();
        let pending = p.pending.clone();
        let start_value = if depth == 1 { start_word } else { 1 };
        'candidate: for x in start_value..=if depth < 2 { start_value } else { 6 } {
            if interrupted() || budget == 0 {
                return None;
            }
            budget -= 1;
            p.rewind(start, &pending);
            for (i, v) in ts.input().skip(word).take(32).enumerate().skip(29) {
                let l = v.lit().not_if(x & (1u32 << (31 - i)) == 0);
                match p.get(l) {
                    -1 => continue 'candidate,
                    0 => p.set(l),
                    _ => (),
                }
            }
            if !p.propagate() {
                continue;
            }
            let state: LitVec = ts
                .latch()
                .map(|v| v.lit().not_if(p.get(ts.next(v.lit())) <= 0))
                .collect();
            if !seen.insert(state.clone()) {
                continue;
            }
            let input = ts
                .input()
                .map(|v| v.lit().not_if(p.get(v.lit()) <= 0))
                .collect();
            property.reset();
            for &l in state.iter() {
                property.set(l);
            }
            let id = nodes.len();
            nodes.push(Node {
                state,
                input,
                parent,
            });
            if property.eval(ts.bad[0], 0) > 0 && !interrupted() {
                return validate(ts, &nodes, id);
            }
            queue.push_back((id, depth + 1));
        }
    }
    None
}

pub(super) fn validity_bit(ts: &Transys) -> Option<Lit> {
    let reset = ts
        .latch()
        .find(|&v| ts.init(v) == Some(Lit::FALSE) && ts.next(v.lit()) == Lit::TRUE)?;
    let valid = ts.latch().find(|&v| {
        let deps = ts.rel.dep(ts.next(v.lit()).var());
        ts.init(v) == Some(Lit::FALSE) && deps.contains(&v) && deps.contains(&reset)
    })?;
    Some(ts.next(valid.lit()))
}

// Some encodings leave the data registers free until a valid transition
// enters the program. Represent the entry by a cube, then enumerate
// distinct valid successors. The final SAT checks also cover invalid
// states and transitions from invalid back to valid.
fn close_valid(ts: &Transys, valid: Lit, stop: impl Fn() -> bool) -> Option<BlProof> {
    let mut prop = Prop::new(ts);
    for v in ts.latch() {
        if let Some(init) = ts.init(v) {
            prop.set(v.lit().not_if(!init.try_constant()?));
        }
    }
    if !prop.force(ts.next(valid)) || !prop.propagate() || stop() {
        return None;
    }
    let entry: Vec<_> = ts
        .latch()
        .filter_map(|v| {
            let x = prop.get(ts.next(v.lit()));
            (x != 0).then_some(v.lit().not_if(x < 0))
        })
        .collect();
    if !entry.contains(&valid) {
        return None;
    }
    let mut s = cadical::CaDiCaL::new();
    ts.load_trans(&mut s, true);
    s.add_clause(&[ts.next(valid)]);
    let mut states = vec![entry];
    let mut k = 0;
    while k < states.len() {
        loop {
            if stop() {
                return None;
            }
            if !s.solve_limited(&states[k], 5000)? {
                break;
            }
            if states.len() >= 64 {
                return None;
            }
            let next = ts
                .latch()
                .map(|v| Some(v.lit().not_if(!s.sat_value(ts.next(v.lit()))?)))
                .collect::<Option<Vec<_>>>()?;
            // A successor already queued for expansion is covered regardless
            // of how many different predecessor states lead to it.
            s.add_clause(&next.iter().map(|&l| !ts.next(l)).collect::<Vec<_>>());
            states.push(next);
        }
        k += 1;
    }
    drop(s);
    let mut proof = ts.clone();
    let cubes: Vec<_> = states.into_iter().map(|st| proof.rel.new_and(st)).collect();
    let p = proof.rel.new_or(std::iter::once(!valid).chain(cubes));
    // Use a fresh solver without the blocking clauses or the validity unit.
    let mut u = TransysUnroll::new(&proof);
    u.unroll();
    let mut s = cadical::CaDiCaL::new();
    u.load_trans(&mut s, 0, true);
    if stop() || s.solve_limited(&[p, ts.bad[0]], 50_000)? {
        return None;
    }
    u.load_trans(&mut s, 1, true);
    if stop() || s.solve_limited(&[p, !u.lit_next(p, 1)], 50_000)? {
        return None;
    }
    // Validity is initially false, so the first disjunct holds at reset.
    if ts.init(valid.var()) != Some(Lit::FALSE) || !valid.polarity() {
        return None;
    }
    proof.bad = LitVec::from(proof.rel.new_or([!p, ts.bad[0]]));
    Some(BlProof::new(proof))
}

impl IC3 {
    pub(super) fn projected_proof(&self) -> Option<BlProof> {
        let ts = &self.ots;
        if !self.cfg.adaptive
            || !ts.constraint.is_empty()
            || ts.bad.len() != 1
            || !(512..=4096).contains(&ts.latch.len())
            || ts.input.len() < ts.latch.len() * 16
            || ts.rel.num_var() > 250_000
            || ts.init.len() > 8
            || self.is_interrupted()
        {
            return None;
        }
        let next = validity_bit(ts)?;
        let valid = ts.latch().find(|&v| ts.next(v.lit()) == next)?.lit();
        close_valid(ts, valid, || self.is_interrupted())
    }
}

// A shallow counterexample on a wide constrained machine may cost less
// than sequential correspondence even when it eliminates most latches.
enum Probe {
    Delayed,
    Burst,
    Functional,
    Valid(Lit),
    Slice(Lit),
    Shallow,
    ClockPrefix,
    Walk,
    OriginalTrace,
}

// Keep just two frames resident. A locally legal input can lead to a
// state with no legal inputs, so ask for a legal continuation as well.
// Only commit the first frame, then try to reach bad from its successor.
fn walk(ts: &Transys, interrupted: impl Fn() -> bool) -> Option<BlCex> {
    if interrupted() {
        return None;
    }
    let mut state = LitVec::new();
    for v in ts.latch() {
        if let Some(init) = ts.init(v) {
            state.push(v.lit().not_if(!init.try_constant()?));
        }
    }
    let mut solver = cadical::CaDiCaL::new();
    let mut u = TransysUnroll::new(ts);
    u.unroll();
    u.load_trans(&mut solver, 0, true);
    u.load_trans(&mut solver, 1, true);
    let mut trace = BlCex::new();
    let mut seen = GHashSet::default();
    for _ in 0..1024 {
        if interrupted() {
            return None;
        }
        state.push(u.lit_next(ts.bad[0], 1));
        if solver.solve_limited(&state, 5000)? {
            let tail = u.cex(&solver);
            trace.state.extend(tail.state);
            trace.input.extend(tail.input);
            return (trace.replay_complete(ts, true) == Some(0)).then_some(trace);
        }
        state.pop();
        if !solver.solve_limited(&state, 5000)? {
            return None;
        }
        let current: LitVec = ts
            .latch()
            .map(|v| solver.sat_value_lit(v))
            .collect::<Option<_>>()?;
        if !seen.insert(current.clone()) {
            return None;
        }
        trace.state.push(current);
        trace.input.push(
            ts.input()
                .map(|v| solver.sat_value_lit(v))
                .collect::<Option<_>>()?,
        );
        state = ts
            .latch()
            .map(|v| Some(v.lit().not_if(!solver.sat_value(ts.next(v.lit()))?)))
            .collect::<Option<_>>()?;
    }
    None
}

pub(super) fn shallow(ts: &Transys, interrupted: impl Fn() -> bool) -> Option<BlCex> {
    if interrupted() {
        return None;
    }
    let mut solver = cadical::CaDiCaL::new();
    let mut unroll = TransysUnroll::new(ts);
    ts.load_init(&mut solver);
    for k in 0..=6 {
        if interrupted() {
            return None;
        }
        unroll.unroll_to(k);
        unroll.load_trans(&mut solver, k, true);
        if solver.solve_limited(&[unroll.lit_next(ts.bad[0], k)], 500) == Some(true) {
            let trace = unroll.cex(&solver);
            return (trace.replay_complete(ts, true) == Some(0)).then_some(trace);
        }
    }
    None
}

// On very large weakly initialized circuits, constructing the first
// frame and eliminating variables can cost more than the witness search.
// Defer that work until the probe fails, retaining cancellation and tracers.
#[derive(Deref, DerefMut)]
struct Deferred {
    source: Option<aig::Aig>,
    #[deref]
    #[deref_mut]
    base: EngineBase,
    pending: Option<(IC3Config, Transys, VarSymbols, Probe)>,
    engine: Option<Box<IC3>>,
    renderer: Option<UiRenderer>,
}

// Deep simulation is cheap when few inputs drive many registers. Prefer
// it on machines with a known reset or very little initialized state.
// A saved-state monitor also admits a direct search for a short cycle.
fn trace_first(ts: &Transys) -> bool {
    let n = ts.latch.len();
    cycle::eligible(ts)
        || (!ts.constraint.is_empty()
            && n >= 64
            && ts.input.len() * 4 < n
            && (ts.init.len() == n || ts.init.len() * 8 <= n)
            && ts.init.values().all(|l| l.try_constant().is_some()))
}

pub(crate) fn build(cfg: IC3Config, ts: Transys, symbols: VarSymbols) -> Box<dyn Engine> {
    build_with_aig(cfg, ts, symbols, None)
}

/// Optionally retain the input gate structure as a guide to delayed writes.
/// The transition system alone defines the verification problem.
pub fn build_with_aig(
    cfg: IC3Config,
    ts: Transys,
    symbols: VarSymbols,
    source: Option<aig::Aig>,
) -> Box<dyn Engine> {
    let probe = if cfg.adaptive && burst::eligible(&ts) {
        Some(Probe::Burst)
    } else if cfg.adaptive && partition::Samples::functional(&ts) {
        Some(Probe::Functional)
    } else if cfg.adaptive
        && ts.rel.num_var() >= 250_000
        && ts.init.len() * 8 < ts.latch.len()
        && (32..=4096).contains(&ts.input.len())
        && ts.latch.len() <= 1024
        && ts.constraint.is_empty()
    {
        validity_bit(&ts).map(Probe::Valid)
    } else if cfg.adaptive
        && (32_768..=250_000).contains(&ts.rel.num_var())
        && (128..=4096).contains(&ts.latch.len())
        && ts.init.len() * 8 < ts.latch.len()
        && ts.input.len() >= ts.latch.len()
        && ts.input.len() <= 32 * ts.latch.len()
        && ts.constraint.is_empty()
    {
        validity_bit(&ts).map(Probe::Slice)
    } else if cfg.adaptive
        && (1..=4).contains(&ts.constraint.len())
        && (128..=2048).contains(&ts.latch.len())
        && ts.init.len() == ts.latch.len()
        && ts.input.len() >= 2 * ts.latch.len()
        && ts.rel.num_var() <= 65_536
    {
        Some(Probe::Walk)
    } else if cfg.adaptive
        && ts.input.len() >= 4096
        && ts.input.len() >= 4 * ts.latch.len()
        && !ts.constraint.is_empty()
        && ts.rel.num_var() <= 150_000
    {
        Some(Probe::Shallow)
    } else if cfg.adaptive && trace_first(&ts) {
        Some(Probe::OriginalTrace)
    } else if cfg.adaptive && super::clock::prefix::eligible(&ts) {
        Some(Probe::ClockPrefix)
    } else if cfg.adaptive && source.is_some() {
        Some(Probe::Delayed)
    } else {
        None
    };
    if let Some(probe) = probe {
        cfg.validate();
        let mut options = cfg.clone();
        options.adapt(&ts);
        if options.adaptive {
            return Box::new(Deferred {
                source,
                base: EngineBase::new(1),
                pending: Some((cfg, ts, symbols, probe)),
                engine: None,
                renderer: None,
            });
        }
    }
    Box::new(IC3::new(cfg, ts, symbols))
}

impl Deferred {
    fn finish_trace(&mut self, trace: BlCex) -> MpMcResult {
        self.set_result(0, McResult::SAT(trace.len() - 1));
        if self.tracer.need_cert() {
            self.tracer
                .trace_cert(&McCertificate::Bl(McBlCertificate::SAT(trace)));
        }
        self.finish_checking()
    }
}

impl Engine for Deferred {
    fn check(&mut self) -> MpMcResult {
        if let Some((mut cfg, mut ts, symbols, probe)) = self.pending.take() {
            let now = Instant::now();
            let interrupted = || self.base.ctrl.is_terminated() || cfg.time_limit_hit(now);
            if let Some(source) = self.source.take()
                && let Some(stages) = super::delayed::prove(&ts, &source, &cfg, &self.base, now)
            {
                self.set_result(0, McResult::UNSAT);
                if self.tracer.need_cert() {
                    // Keep the original AND definitions for the external
                    // transition check. The compact search relation has the
                    // same inputs and latches but can absorb shared gates.
                    let raw = Transys::from_aig(&source, false);
                    let proof = super::delayed::proof(raw, stages);
                    self.tracer
                        .trace_cert(&McCertificate::Bl(McBlCertificate::UNSAT(proof)));
                }
                return self.finish_checking();
            }
            // Different exits may belong to different programs. After
            // trying one loop symbolically, search the other loop using
            // concrete inputs before building a two-step proof over both.
            let mut dispatched = false;
            if let Probe::Valid(valid) = probe
                && let Some(header) = slice::location(&ts)
            {
                if let Some(trace) = slice::branch(&ts, valid, &header, || {
                    interrupted() || now.elapsed().as_secs() >= 12
                }) {
                    let depth = trace.len() - 1;
                    log::info!("IC3 replayed a branch exit at depth {depth}");
                    return self.finish_trace(trace);
                }
                dispatched = true;
                if let Some((start, offset)) = loop_word(&ts, valid, interrupted) {
                    if let Some(trace) = explore_word(&ts, valid, start, offset, None, interrupted)
                    {
                        let depth = trace.len() - 1;
                        log::info!("IC3 replayed a concrete branch at depth {depth}");
                        return self.finish_trace(trace);
                    }
                    if let Some(proof) =
                        slice::composition::prove(&ts, valid, &header, offset, || {
                            interrupted() || now.elapsed().as_secs() >= 52
                        })
                    {
                        log::info!("IC3 proved a composite invariant over program locations");
                        self.set_result(0, McResult::UNSAT);
                        if self.tracer.need_cert() {
                            self.tracer
                                .trace_cert(&McCertificate::Bl(McBlCertificate::UNSAT(proof)));
                        }
                        return self.finish_checking();
                    }
                }
            }

            if matches!(probe, Probe::Valid(_) | Probe::Functional)
                && !dispatched
                && !interrupted()
                && let Some(mut samples) = partition::Samples::new(&ts)
            {
                // Only relational encodings use a validity bit to
                // generate concrete representatives. Functional inputs
                // leave the sample table empty and use whole control rows.
                if let Probe::Valid(valid) = probe
                    && let Some(trace) =
                        explore_word(&ts, valid, 1, 0, Some(&mut samples), interrupted)
                {
                    return self.finish_trace(trace);
                }
                // A user-supplied longer deadline can accommodate more
                // backward obligations. Keep the default probe budget.
                let limit = cfg.time_limit.unwrap_or(60).max(60);
                let budget = limit - 2;
                // The shared transition query is selected structurally.
                // Separate queries can also fold gates on a longer deadline.
                if let Some(()) = samples.close(&mut ts, limit > 60, || {
                    interrupted() || now.elapsed().as_secs() >= budget
                }) {
                    log::info!("IC3 proved a backward closure over word predicates");
                    self.set_result(0, McResult::UNSAT);
                    if self.tracer.need_cert() {
                        let proof = BlProof::new(ts);
                        self.tracer
                            .trace_cert(&McCertificate::Bl(McBlCertificate::UNSAT(proof)));
                    }
                    return self.finish_checking();
                }
            }
            if matches!(probe, Probe::Valid(_))
                && ts.rel.num_var() <= 2_500_000
                && ts.input.len() >= ts.latch.len()
                && let Some(cases) =
                    partition::prove(&ts, || interrupted() || now.elapsed().as_secs() >= 48)
            {
                log::info!("IC3 ruled out all two-step predecessors in {cases} cases");
                self.set_result(0, McResult::UNSAT);
                if self.tracer.need_cert() {
                    let proof = crate::kind::Kind::induction_proof(ts, 2, Default::default(), 0);
                    self.tracer
                        .trace_cert(&McCertificate::Bl(McBlCertificate::UNSAT(proof)));
                }
                return self.finish_checking();
            }
            let result = match probe {
                Probe::Burst => burst::search(&ts, interrupted),
                Probe::Functional | Probe::Delayed => None,
                Probe::Valid(valid) if dispatched => explore(&ts, valid, interrupted),
                Probe::Valid(valid) => {
                    dispatch(&ts, valid, interrupted).or_else(|| explore(&ts, valid, interrupted))
                }
                Probe::Slice(valid) => slice::search(&ts, valid, interrupted)
                    .or_else(|| dispatch(&ts, valid, interrupted)),
                Probe::Shallow => shallow(&ts, interrupted),
                Probe::ClockPrefix => super::clock::prefix::search(&ts, interrupted),
                Probe::Walk => walk(&ts, interrupted),
                Probe::OriginalTrace => TraceSearch {
                    ts: &ts,
                    cfg: &cfg,
                    interrupted,
                }
                .run(),
            };
            if let Some(trace) = result {
                let depth = trace.len() - 1;
                log::info!("IC3 replayed a concrete trace at depth {depth} before preprocessing");
                return self.finish_trace(trace);
            }
            if matches!(probe, Probe::Slice(_))
                && let Some(proof) = super::offset::prove(&ts, &cfg, &self.base, now)
            {
                log::info!("IC3 proved a bounded difference invariant before preprocessing");
                self.set_result(0, McResult::UNSAT);
                if self.tracer.need_cert() {
                    self.tracer
                        .trace_cert(&McCertificate::Bl(McBlCertificate::UNSAT(proof)));
                }
                return self.finish_checking();
            }
            if interrupted() {
                return self.finish_checking();
            }
            if let Some(limit) = cfg.time_limit {
                cfg.time_limit = Some(limit.saturating_sub(now.elapsed().as_secs()));
            }
            let mut engine = Box::new(IC3::new(cfg, ts, symbols));
            engine.tried_original_trace = matches!(probe, Probe::OriginalTrace);
            self.engine = Some(engine);
        }
        let Some(engine) = self.engine.as_mut() else {
            return self.result.clone();
        };
        if let Some(ui) = self.renderer.take() {
            engine.set_ui(ui);
        }
        std::mem::swap(&mut self.base, &mut engine.base);
        let result = engine.check();
        std::mem::swap(&mut self.base, &mut engine.base);
        result
    }
    fn set_ui(&mut self, renderer: UiRenderer) {
        self.renderer = Some(renderer);
    }
    fn statistic(&mut self) {
        if let Some(engine) = &mut self.engine {
            engine.statistic();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn circuit() -> (Transys, Lit) {
        let mut ts = Transys::new();
        for _ in 0..32 {
            let v = ts.new_var();
            ts.add_input(v);
        }
        let choice = ts.new_var();
        ts.add_input(choice);
        let x = ts.new_var();
        let valid = ts.rel.new_xor(x.lit(), choice.lit());
        ts.add_latch(x, Some(Lit::FALSE), choice.lit());
        ts.bad.push(x.lit());
        (ts, valid)
    }

    #[test]
    fn switch_to_the_input_word_that_drives_the_loop() {
        let mut ts = Transys::new();
        for _ in 0..64 {
            let i = ts.new_var();
            ts.add_input(i);
        }
        let choice = ts.input[31].lit();
        let data = ts.input[63].lit();
        let reset = ts.new_var();
        let armed = ts.new_var();
        let x = ts.new_var();
        let y = ts.new_var();
        ts.add_latch(reset, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(armed, Some(Lit::FALSE), reset.lit());
        ts.add_latch(x, Some(Lit::FALSE), choice);
        ts.add_latch(y, Some(Lit::FALSE), data);
        let valid = ts.rel.new_or([!armed.lit(), !choice]);
        ts.bad.push(y.lit());
        assert!(dispatch(&ts, valid, || true).is_none());
        let path = dispatch(&ts, valid, || false).unwrap();
        assert_eq!(path.len(), 4);
        assert_eq!(path.replay_complete(&ts, true), Some(0));
        ts.constraint.push(!data);
        assert!(dispatch(&ts, valid, || false).is_none());
    }

    #[test]
    fn sibling_inputs_restore_the_parent_and_its_unresolved_clauses() {
        let (ts, valid) = circuit();
        let x = ts.latch[0].lit();
        let choice = ts.input[32].lit();
        let mut p = Prop::new(&ts);
        assert!(p.force(valid));
        assert!(p.propagate());
        let start = p.changed.len();
        let pending = p.pending.clone();
        for value in [x, !x, x] {
            p.rewind(start, &pending);
            assert_eq!(p.get(x), 0);
            assert_eq!(p.get(choice), 0);
            assert_eq!(p.get(valid), 1);
            p.set(value);
            assert!(p.propagate());
            assert_eq!(p.get(choice), -p.get(x));
        }
        p.reset();
        assert_eq!(p.get(valid), 0);
    }

    #[test]
    fn valid_closure_checks_every_successor_and_reentry() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let valid = ts.new_var();
        let reset = ts.new_var();
        let data = ts.new_var();
        let active = ts.rel.new_or([!reset.lit(), valid.lit()]);
        let next = ts.rel.new_and([active, !input.lit()]);
        ts.add_latch(valid, Some(Lit::FALSE), next);
        ts.add_latch(reset, Some(Lit::FALSE), Lit::TRUE);
        ts.add_latch(data, None, input.lit());
        let bad = ts.rel.new_and([valid.lit(), data.lit()]);
        ts.bad.push(bad);
        assert!(close_valid(&ts, valid.lit(), || false).is_some());
        assert!(close_valid(&ts, valid.lit(), || true).is_none());
        // A second legal successor can set the data bit.
        let update = ts.rel.new_or([next, valid.lit()]);
        ts.next.insert(valid, update);
        assert!(close_valid(&ts, valid.lit(), || false).is_none());
        // An invalid state can reenter without satisfying the entry cube.
        let reenter = ts.rel.new_and([!valid.lit(), reset.lit()]);
        let update = ts.rel.new_or([next, reenter]);
        ts.next.insert(valid, update);
        assert!(close_valid(&ts, valid.lit(), || false).is_none());
    }

    #[test]
    fn speculative_assignment_is_checked_on_the_original_circuit() {
        let (mut ts, valid) = circuit();
        let witness = explore(&ts, valid, || false).unwrap();
        assert_eq!(witness.len(), 2);
        assert_eq!(witness.replay_complete(&ts, true), Some(0));
        assert!(explore(&ts, valid, || true).is_none());
        ts.constraint.push(!ts.input[32].lit());
        assert!(explore(&ts, valid, || false).is_none());
    }

    #[test]
    fn two_frame_walk_obeys_constraints_through_the_last_step() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        ts.constraint.push(input.lit());
        let mut last = input.lit();
        for _ in 0..64 {
            let q = ts.new_var();
            ts.add_latch(q, Some(Lit::FALSE), last);
            last = q.lit();
        }
        ts.bad.push(last);
        assert!(walk(&ts, || true).is_none());
        let trace = walk(&ts, || false).unwrap();
        assert_eq!(trace.len(), 65);
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
        ts.constraint.push(!last);
        assert!(walk(&ts, || false).is_none());
        ts.constraint.clear();
        ts.constraint.push(!input.lit());
        assert!(walk(&ts, || false).is_none());
    }

    #[test]
    fn shallow_probe_checks_the_last_input_constraint() {
        let mut ts = Transys::new();
        let x = ts.new_var();
        let a = ts.new_var();
        ts.add_input(a);
        ts.add_latch(x, Some(Lit::FALSE), a.lit());
        ts.bad.push(ts.rel.new_and([x.lit(), !a.lit()]));
        assert!(shallow(&ts, || true).is_none());
        assert_eq!(shallow(&ts, || false).unwrap().len(), 2);
        ts.constraint.push(a.lit());
        assert!(shallow(&ts, || false).is_none());
    }

    #[test]
    fn original_trace_only_skips_frame_construction_on_a_hit() {
        for enabled in [true, false] {
            let mut ts = Transys::new();
            let input = ts.new_var();
            ts.add_input(input);
            ts.constraint.push(input.lit().not_if(!enabled));
            let mut signal = input.lit();
            for _ in 0..64 {
                let q = ts.new_var();
                ts.add_latch(q, Some(Lit::FALSE), signal);
                signal = q.lit();
            }
            ts.bad.push(signal);
            assert!(trace_first(&ts));
            let mut engine = Deferred {
                source: None,
                base: EngineBase::new(1),
                pending: Some((
                    IC3Config::default(),
                    ts,
                    VarSymbols::default(),
                    Probe::OriginalTrace,
                )),
                engine: None,
                renderer: None,
            };
            let result = engine.check()[0];
            if enabled {
                assert_eq!(result, McResult::SAT(64));
                assert!(engine.engine.is_none());
            } else {
                assert_eq!(result, McResult::UNSAT);
                assert!(engine.engine.as_ref().unwrap().tried_original_trace);
            }
        }
    }

    #[test]
    fn failed_probe_transfers_control_to_ic3() {
        let (ts, _) = circuit();
        let mut engine = Deferred {
            source: None,
            base: EngineBase::new(1),
            pending: Some((
                IC3Config::default(),
                ts,
                VarSymbols::default(),
                Probe::Valid(Lit::FALSE),
            )),
            engine: None,
            renderer: None,
        };
        let ctrl = engine.get_ctrl();
        assert_eq!(engine.check()[0], McResult::SAT(1));
        assert!(std::sync::Arc::ptr_eq(&ctrl, &engine.get_ctrl()));
        assert!(engine.engine.is_some());
    }
}
