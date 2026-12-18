//! Search past a long initialization sequence without unfolding it into SAT.
//! Simulate a fixed input until a burst of state changes follows a quiet
//! interval. Leave data entering the monitor symbolic for a short suffix.
//! Both the drive pattern and the registers presumed to retain their initial
//! values are guesses. Only a complete trace through the original CNF counts.
use crate::{
    BlCex,
    ic3::clock::symbolic::{Circuit, Wire, edge, get, index},
    transys::{Transys, TransysIf},
};
use aig::Aig;
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};

const WINDOW: usize = 20;
const MAX_PREFIX: usize = 2048;
const MAX_TRACE_LITERALS: usize = 128 * 1024 * 1024;

pub(super) fn eligible(ts: &Transys) -> bool {
    ts.constraint.len() == 1
        && ts.bad.len() == 1
        && ts.latch.len() >= 32_768
        && ts.input.len() >= 1024
        && ts.init.len() * 4 < ts.latch.len()
        && ts.rel.num_var() <= 2_000_000
        && ts.init.values().all(|x| x.try_constant().is_some())
}

// Inputs and latches are consecutive in Aig::from(ts). Keep the hot loop
// over a flat array, with identical wire numbering in both simulations.
struct Network {
    inputs: usize,
    next: Vec<Wire>,
    gates: Vec<[Wire; 2]>,
    constraint: Wire,
    bad: Wire,
}

impl Network {
    fn new(ts: &Transys) -> Self {
        let a = Aig::from(ts);
        let inputs = a.inputs.len();
        let first = inputs + a.latchs.len() + 1;
        let gates = (first..a.num_nodes() as usize)
            .map(|j| {
                let g = a.nodes[j as u32];
                [edge(g.fanin0), edge(g.fanin1)]
            })
            .collect();
        Self {
            inputs,
            gates,
            next: a.latchs.iter().map(|r| edge(r.next)).collect(),
            constraint: edge(a.constraints[0]),
            bad: edge(a.bads[0]),
        }
    }

    fn first_gate(&self) -> usize {
        1 + self.inputs + self.next.len()
    }

    fn evaluate(&self, row: &mut [Wire], state: &[Wire], mut and: impl FnMut(Wire, Wire) -> Wire) {
        let first = self.first_gate();
        row[1 + self.inputs..first].copy_from_slice(state);
        for (j, &[a, b]) in self.gates.iter().enumerate() {
            row[first + j] = and(get(row, a), get(row, b));
        }
    }

    fn advance(&self, row: &[Wire], state: &mut [Wire]) -> usize {
        let mut changed = 0;
        for (s, &q) in state.iter_mut().zip(&self.next) {
            let next = get(row, q);
            changed += usize::from(*s != next);
            *s = next;
        }
        changed
    }
}

#[derive(Clone, Copy, Default)]
struct Use {
    bad: bool,
    constraint: bool,
    paths: u8,
    refs: u8,
    next_bad: bool,
    next_constraint: bool,
    next_constraint_only: bool,
}

struct Drive {
    state_monitor: bool,
    prefix: Vec<Wire>,
    high: Vec<usize>,
    symbolic: Vec<usize>,
    retained: Vec<usize>,
}

impl Drive {
    fn infer(net: &Network, ts: &Transys) -> Option<Self> {
        let first = net.first_gate();
        let mut uses = vec![Use::default(); first + net.gates.len()];
        uses[index(net.bad)].bad = true;
        uses[index(net.constraint)].constraint = true;
        for &q in &net.next {
            let u = &mut uses[index(q)];
            u.paths = u.paths.saturating_add(1);
        }
        // Count paths to next-state functions, saturating once we know
        // that a bit is shared widely. Track the two monitor cones separately.
        for (j, gate) in net.gates.iter().enumerate().rev() {
            let out = uses[first + j];
            for &q in gate {
                let u = &mut uses[index(q)];
                u.bad |= out.bad;
                u.constraint |= out.constraint;
                u.refs = u.refs.saturating_add(1);
                u.paths = u.paths.saturating_add(out.paths);
            }
        }
        // Cross exactly one register boundary. A payload bit often
        // reaches an assumption one tick before reaching the comparison.
        for (j, &q) in net.next.iter().enumerate() {
            let reg = uses[net.inputs + 1 + j];
            let u = &mut uses[index(q)];
            u.next_bad |= reg.bad;
            u.next_constraint |= reg.constraint;
            u.next_constraint_only |= reg.constraint && !reg.bad;
        }
        for (j, gate) in net.gates.iter().enumerate().rev() {
            let out = uses[first + j];
            for &q in gate {
                let u = &mut uses[index(q)];
                u.next_bad |= out.next_bad;
                u.next_constraint |= out.next_constraint;
                u.next_constraint_only |= out.next_constraint_only;
            }
        }
        let state_monitor = !uses[1..=net.inputs].iter().any(|u| u.bad);
        let mut prefix = vec![0; net.inputs];
        let mut high = vec![];
        let mut symbolic = vec![];
        let mut source = vec![false; uses.len()];
        for x in 1..=net.inputs {
            let u = uses[x];
            if u.bad || u.paths == 0 {
                continue;
            }
            let narrow = u.paths < 32;
            let trigger = u.paths == 1 && u.next_bad && u.next_constraint;
            if narrow && !u.constraint && !trigger {
                prefix[x - 1] = 1;
                source[x] = u.refs == 1 && u.paths == 1 && u.next_constraint_only;
            }
            // A dedicated reset input can initialize a register used by
            // both the assumptions and the error comparison. Its retained
            // value and its future inputs are independent choices.
            if state_monitor && trigger && u.refs == 1 {
                source[x] = true;
            }
            if trigger || (u.refs > 1 && (u.constraint || narrow && u.next_constraint_only)) {
                symbolic.push(x);
            } else if !u.constraint
                && !narrow
                && (2..=16).contains(&u.refs)
                && (!u.next_bad || u.next_constraint_only)
            {
                high.push(x);
            }
        }
        let max_width = if state_monitor { 4096 } else { 1024 };
        if high.is_empty() || symbolic.is_empty() || symbolic.len() > max_width {
            return None;
        }
        // An independent input dedicated to a register may supply its
        // reset value. Try restoring the observed payload at time zero.
        for (j, &[a, b]) in net.gates.iter().enumerate() {
            source[first + j] = source[index(a)] || source[index(b)];
        }
        let retained: Vec<_> = ts
            .latch()
            .enumerate()
            .filter_map(|(j, v)| (ts.init(v).is_none() && source[index(net.next[j])]).then_some(j))
            .collect();
        Some(Self {
            state_monitor,
            prefix,
            high,
            symbolic,
            retained,
        })
    }
}

// During the quiet part of initialization, only a few registers switch.
// Store the fanout of each wire as a slice of gate indices. A single
// forward scan of the pending bits visits each affected gate at most once.
struct Changes {
    offsets: Vec<usize>,
    fanout: Vec<u32>,
    pending: Vec<u64>,
}

impl Changes {
    fn new(net: &Network) -> Self {
        let mut offsets = vec![0; net.first_gate() + net.gates.len() + 1];
        for &input in net.gates.iter().flatten() {
            offsets[index(input)] += 1;
        }
        let mut end = 0;
        for n in &mut offsets {
            end += *n;
            *n = end;
        }
        let mut fanout = vec![0; end];
        for (gate, inputs) in net.gates.iter().enumerate() {
            for &input in inputs {
                let start = &mut offsets[index(input)];
                *start -= 1;
                fanout[*start] = gate as u32;
            }
        }
        Self {
            offsets,
            fanout,
            pending: vec![0; net.gates.len().div_ceil(64)],
        }
    }

    fn mark(&mut self, v: usize) {
        for &j in &self.fanout[self.offsets[v]..self.offsets[v + 1]] {
            self.pending[j as usize / 64] |= 1u64 << (j % 64);
        }
    }

    // row still holds the previous concrete evaluation with the same inputs.
    fn update(&mut self, net: &Network, row: &mut [Wire], state: &[Wire]) {
        let first = net.first_gate();
        for (j, &bit) in state.iter().enumerate() {
            let v = 1 + net.inputs + j;
            if row[v] != bit {
                row[v] = bit;
                self.mark(v);
            }
        }
        for k in 0..self.pending.len() {
            while self.pending[k] != 0 {
                let j = 64 * k + self.pending[k].trailing_zeros() as usize;
                self.pending[k] &= self.pending[k] - 1;
                let [a, b] = net.gates[j];
                let bit = get(row, a) & get(row, b);
                if row[first + j] != bit {
                    row[first + j] = bit;
                    self.mark(first + j);
                }
            }
        }
    }
}

fn warmup(
    net: &Network,
    input: &[Wire],
    state: &mut [Wire],
    row: &mut [Wire],
    stop: &impl Fn() -> bool,
) -> Option<usize> {
    row[1..=net.inputs].copy_from_slice(input);
    let mut quiet = 0;
    let mut changes = Changes::new(net);
    for t in 0..MAX_PREFIX {
        if stop() {
            return None;
        }
        if t == 0 {
            net.evaluate(row, state, |x, y| x & y);
        } else {
            changes.update(net, row, state);
        }
        if get(row, net.constraint) == 0 {
            return None;
        }
        if net.advance(row, state) >= 32 {
            if quiet >= 64 {
                return Some(t + 1);
            }
            quiet = 0;
        } else {
            quiet += 1;
        }
    }
    None
}

// Send only the fanin cones of the suffix constraints and error to SAT.
// Number a shared gate on its first visit, after both of its children.
fn encode(d: &Circuit, mapped: &mut Vec<Lit>, sat: &mut CaDiCaL, root: Wire) -> Lit {
    mapped.resize(d.gates.len(), Lit::FALSE);
    let mut stack = vec![(index(root), false)];
    while let Some((v, expanded)) = stack.pop() {
        if v == 0 || mapped[v] != Lit::FALSE {
            continue;
        }
        let [a, b] = d.gates[v];
        if !expanded {
            stack.extend([(v, true), (index(a), false), (index(b), false)]);
            continue;
        }
        let [x, y] = [a, b].map(|w| mapped[index(w)].not_if(w & 1 != 0));
        let z = sat.new_var().lit();
        mapped[v] = z;
        sat.add_clause(&[!z, x]);
        sat.add_clause(&[!z, y]);
        sat.add_clause(&[z, !x, !y]);
    }
    mapped[index(root)].not_if(root & 1 != 0)
}

fn suffix(
    net: &Network,
    drive: &Drive,
    state: &mut [Wire],
    row: &mut [Wire],
    initial: &mut [Wire],
    stop: &impl Fn() -> bool,
) -> Option<Vec<Vec<Wire>>> {
    let width = drive.symbolic.len();
    let leaves = width * WINDOW + drive.retained.len();
    let mut d = Circuit::new(leaves);
    let mut sat = CaDiCaL::new();
    sat.new_var_to(Var::new(leaves));
    sat.add_clause(&[Lit::TRUE]);
    let mut mapped = vec![Lit::FALSE];
    mapped.extend((1..=leaves).map(|j| Var::new(j).lit()));
    for (j, &r) in drive.retained.iter().enumerate() {
        state[r] = Circuit::leaf(width * WINDOW + j + 1);
    }
    row[1..=net.inputs].fill(0);
    for &x in &drive.high {
        row[x] = 1;
    }
    let mut errors = Vec::with_capacity(WINDOW);
    let mut probe = drive.state_monitor;
    let mut found = false;
    for k in 0..WINDOW {
        if stop() || d.gates.len() > 4_000_000 {
            return None;
        }
        for (j, &x) in drive.symbolic.iter().enumerate() {
            row[x] = Circuit::leaf(width * k + j + 1);
        }
        net.evaluate(row, state, |x, y| d.and(x, y));
        let legal = encode(&d, &mut mapped, &mut sat, get(row, net.constraint));
        sat.add_clause(&[legal]);
        let bad = encode(&d, &mut mapped, &mut sat, get(row, net.bad));
        errors.push(bad);
        // A registered comparison may be enabled for just one cycle.
        // Try its first potentially bad frame before requiring a legal
        // continuation through the rest of the window.
        if probe && bad != Lit::FALSE {
            probe = false;
            if stop() {
                return None;
            }
            if sat.solve_limited(&[bad], 5_000) == Some(true) {
                found = true;
                break;
            }
        }
        net.advance(row, state);
    }
    // Otherwise check the end. If it is safe under the guesses, try any
    // earlier violation with a legal continuation in this same window.
    // Replay stops at the first error and discards that continuation.
    if stop() {
        return None;
    }
    let length = errors.len();
    if !found && !sat.solve_limited(&[errors.pop()?], 10_000)? {
        sat.add_clause(&errors);
        if stop() || !sat.solve_limited(&[], 2000)? {
            return None;
        }
    }
    if stop() {
        return None;
    }
    let value = |j: usize| u32::from(sat.sat_value(mapped[j + 1]).unwrap_or(false));
    for (j, &r) in drive.retained.iter().enumerate() {
        initial[r] = value(width * WINDOW + j);
    }
    let mut inputs = Vec::with_capacity(length);
    for k in 0..length {
        for (j, &x) in drive.symbolic.iter().enumerate() {
            row[x] = value(width * k + j);
        }
        inputs.push(row[1..=net.inputs].to_vec());
    }
    Some(inputs)
}

fn replay<'a>(
    ts: &Transys,
    net: &Network,
    mut state: Vec<Wire>,
    row: &mut [Wire],
    inputs: impl Iterator<Item = &'a [Wire]>,
    stop: &impl Fn() -> bool,
) -> Option<BlCex> {
    let mut trace = BlCex::new();
    let mut changes = Changes::new(net);
    for input in inputs {
        if stop() {
            return None;
        }
        if trace.len() > 0 && &row[1..=net.inputs] == input {
            changes.update(net, row, &state);
        } else {
            row[1..=net.inputs].copy_from_slice(input);
            net.evaluate(row, &state, |x, y| x & y);
        }
        if get(row, net.constraint) == 0 {
            return None;
        }
        trace.input.push(
            ts.input()
                .zip(input)
                .map(|(v, &b)| v.lit().not_if(b == 0))
                .collect(),
        );
        trace.state.push(
            ts.latch()
                .zip(&state)
                .map(|(v, &b)| v.lit().not_if(b == 0))
                .collect(),
        );
        if get(row, net.bad) != 0 {
            return (trace.replay_complete(ts, true) == Some(0)).then_some(trace);
        }
        net.advance(row, &mut state);
    }
    None
}

pub(super) fn search(ts: &Transys, stop: impl Fn() -> bool) -> Option<BlCex> {
    if stop() {
        return None;
    }
    let net = Network::new(ts);
    let drive = Drive::infer(&net, ts)?;
    let mut initial: Vec<_> = ts
        .latch()
        .map(|v| u32::from(ts.init(v) == Some(Lit::TRUE)))
        .collect();
    let mut state = initial.clone();
    let mut row = vec![0; net.first_gate() + net.gates.len()];
    let length = warmup(&net, &drive.prefix, &mut state, &mut row, &stop)?;
    if (length + WINDOW) * (net.inputs + state.len()) > MAX_TRACE_LITERALS {
        return None;
    }
    log::debug!(
        "IC3 simulating {length} initialization steps with {} symbolic inputs per later step",
        drive.symbolic.len()
    );
    let tail = suffix(&net, &drive, &mut state, &mut row, &mut initial, &stop)?;
    let inputs =
        std::iter::repeat_n(drive.prefix.as_slice(), length).chain(tail.iter().map(Vec::as_slice));
    let trace = replay(ts, &net, initial, &mut row, inputs, &stop)?;
    log::info!("IC3 replayed a symbolic suffix after {length} initialization steps");
    Some(trace)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shared_enable(ts: &mut Transys, enable: Var) -> Var {
        let phase = ts.new_var();
        ts.add_latch(phase, Some(Lit::FALSE), Lit::TRUE);
        for sign in [false, true] {
            let shared = ts.rel.new_and([enable.lit(), phase.lit().not_if(sign)]);
            for _ in 0..16 {
                let bit = ts.new_var();
                ts.add_latch(bit, Some(Lit::FALSE), shared);
            }
        }
        phase
    }

    #[test]
    fn a_reset_payload_can_feed_both_monitor_cones() {
        let mut ts = Transys::new();
        let load = ts.new_var();
        let payload = ts.new_var();
        let enable = ts.new_var();
        for i in [load, payload, enable] {
            ts.add_input(i);
        }
        let saved = ts.new_var();
        let new = ts.rel.new_and([load.lit(), payload.lit()]);
        let old = ts.rel.new_and([!load.lit(), saved.lit()]);
        let next = ts.rel.new_or([new, old]);
        ts.add_latch(saved, None, next);
        let phase = shared_enable(&mut ts, enable);
        ts.constraint
            .push(ts.rel.new_or([saved.lit(), !phase.lit()]));
        ts.bad.push(ts.rel.new_and([saved.lit(), phase.lit()]));
        let net = Network::new(&ts);
        let drive = Drive::infer(&net, &ts).unwrap();
        assert!(drive.state_monitor);
        assert!(drive.symbolic.contains(&2));
        assert_eq!(drive.retained, [0]);
        ts.init.insert(saved, Lit::FALSE);
        let drive = Drive::infer(&Network::new(&ts), &ts).unwrap();
        assert!(drive.retained.is_empty());
    }

    #[test]
    fn wide_symbolic_inputs_are_reserved_for_state_monitors() {
        let mut ts = Transys::new();
        let enable = ts.new_var();
        let direct = ts.new_var();
        ts.add_input(enable);
        ts.add_input(direct);
        let phase = shared_enable(&mut ts, enable);
        let mut any = Lit::FALSE;
        for _ in 0..1025 {
            let x = ts.new_var();
            ts.add_input(x);
            let q = ts.new_var();
            ts.add_latch(q, Some(Lit::FALSE), x.lit());
            any = ts.rel.new_or([any, q.lit()]);
        }
        ts.constraint.push(ts.rel.new_or([!phase.lit(), any]));
        ts.bad.push(any);
        let drive = Drive::infer(&Network::new(&ts), &ts).unwrap();
        assert_eq!(drive.symbolic.len(), 1025);
        ts.bad[0] = ts.rel.new_and([any, direct.lit()]);
        assert!(Drive::infer(&Network::new(&ts), &ts).is_none());
    }

    #[test]
    fn a_legal_error_need_not_have_a_legal_successor() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        let active = ts.new_var();
        ts.add_latch(active, Some(Lit::FALSE), input.lit());
        let done = ts.new_var();
        ts.add_latch(done, Some(Lit::FALSE), active.lit());
        ts.constraint.push(!done.lit());
        ts.bad.push(active.lit());
        let net = Network::new(&ts);
        let drive = Drive {
            state_monitor: true,
            prefix: vec![0],
            high: vec![],
            symbolic: vec![1],
            retained: vec![],
        };
        let mut row = vec![0; net.first_gate() + net.gates.len()];
        let mut initial = vec![0, 0];
        let tail = suffix(&net, &drive, &mut [0, 0], &mut row, &mut initial, &|| false).unwrap();
        assert_eq!(tail.len(), 2);
        let trace = replay(
            &ts,
            &net,
            initial,
            &mut row,
            tail.iter().map(Vec::as_slice),
            &|| false,
        )
        .unwrap();
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
    }

    #[test]
    fn discover_a_trigger_and_a_shared_enable() {
        let mut ts = Transys::new();
        let trigger = ts.new_var();
        let enable = ts.new_var();
        ts.add_input(trigger);
        ts.add_input(enable);
        let latch = |ts: &mut Transys, next| {
            let q = ts.new_var();
            ts.add_latch(q, Some(Lit::FALSE), next);
            q.lit()
        };
        let mut ready = Lit::TRUE;
        for _ in 0..70 {
            ready = latch(&mut ts, ready);
        }
        for _ in 0..32 {
            latch(&mut ts, ready);
        }
        let on = ts.rel.new_and([enable.lit(), ready]);
        let off = ts.rel.new_and([enable.lit(), !ready]);
        let enabled = latch(&mut ts, on);
        for _ in 0..31 {
            latch(&mut ts, off);
        }
        let active = latch(&mut ts, enabled);
        let request = latch(&mut ts, trigger.lit());
        ts.constraint.push(ts.rel.new_or([ready, !request]));
        ts.bad.push(ts.rel.new_and([active, request]));
        let trace = search(&ts, || false).unwrap();
        assert!(trace.len() > 71);
        assert_eq!(trace.replay_complete(&ts, true), Some(0));
    }

    #[test]
    fn wait_for_quiet_then_switch_on_a_burst() {
        // A single rising edge travels along a shift register. Its last
        // stage is copied to 32 registers simultaneously on the next tick.
        let mut next = vec![1];
        next.extend((2..65).map(Circuit::leaf));
        next.extend([Circuit::leaf(65); 32]);
        let mut net = Network {
            inputs: 1,
            next,
            gates: vec![],
            constraint: 1,
            bad: 0,
        };
        let run = |net: &Network, stop: bool| {
            let mut state = vec![0; net.next.len()];
            let mut row = vec![0; net.first_gate()];
            warmup(net, &[0], &mut state, &mut row, &|| stop)
        };
        assert_eq!(run(&net, true), None);
        assert_eq!(run(&net, false), Some(65));
        net.constraint = 0;
        assert_eq!(run(&net, false), None);
        net.constraint = 1;
        net.next[64..].fill(Circuit::leaf(64));
        assert_eq!(run(&net, false), None);
    }

    #[test]
    fn a_symbolic_initial_value_must_survive_the_concrete_prefix() {
        for retained in [true, false] {
            let mut ts = Transys::new();
            let x = ts.new_var();
            ts.add_input(x);
            let q = ts.new_var();
            ts.add_latch(q, None, if retained { q.lit() } else { Lit::FALSE });
            let phase = ts.new_var();
            ts.add_latch(phase, Some(Lit::FALSE), !phase.lit());
            ts.constraint.push(ts.rel.new_or([!x.lit(), !phase.lit()]));
            ts.bad.push(ts.rel.new_and([x.lit(), q.lit()]));
            let net = Network::new(&ts);
            let drive = Drive {
                state_monitor: false,
                prefix: vec![0],
                symbolic: vec![1],
                high: vec![],
                retained: vec![0],
            };
            let mut row = vec![0; net.first_gate() + net.gates.len()];
            let mut initial = vec![0, 0];
            // Phase disallows the error on the last tick. The earlier
            // query can choose q=true even if the prefix cleared it.
            let tail =
                suffix(&net, &drive, &mut [0, 0], &mut row, &mut initial, &|| false).unwrap();
            assert_eq!(initial, [1, 0]);
            let inputs = std::iter::repeat_n(drive.prefix.as_slice(), 2)
                .chain(tail.iter().map(Vec::as_slice));
            let trace = replay(&ts, &net, initial, &mut row, inputs, &|| false);
            assert_eq!(trace.is_some(), retained);
            if let Some(trace) = trace {
                assert_eq!(trace.replay_complete(&ts, true), Some(0));
            }
        }
    }

    #[test]
    fn changed_gates_match_a_full_scan_across_word_boundaries() {
        // Two overlapping chains reconverge in every block. Multiple
        // simultaneous changes may leave a gate's output unchanged.
        for len in [0, 1, 63, 64, 65, 129] {
            let mut net = Network {
                inputs: 1,
                next: vec![0; 4],
                gates: vec![],
                constraint: 1,
                bad: 0,
            };
            for j in 0..len {
                let last = net.first_gate() + j - 1;
                net.gates.push([
                    Circuit::leaf(last) ^ 1,
                    Circuit::leaf(1 + j % 4) ^ (j % 2) as Wire,
                ]);
            }
            let mut row = vec![0; net.first_gate() + len];
            row[1] = 1;
            net.evaluate(&mut row, &[0; 4], |x, y| x & y);
            let mut full = row.clone();
            let mut changes = Changes::new(&net);
            for from in 0u32..16 {
                for to in 0u32..16 {
                    for word in [from, to] {
                        let state: [Wire; 4] = std::array::from_fn(|j| (word >> j) & 1);
                        changes.update(&net, &mut row, &state);
                        net.evaluate(&mut full, &state, |x, y| x & y);
                        assert_eq!(row, full);
                    }
                }
            }
        }
    }
}
