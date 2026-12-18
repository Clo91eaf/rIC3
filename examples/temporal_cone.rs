//! Compare full and demand-driven AIG expansion from reset through LAST.
//! Both builds substitute inputs forced by environment constraints. In verify
//! mode the two expansions share a structural hash table, so equality of their
//! output literals establishes equality of the represented Boolean functions.
//! With a guard, search for counterexamples under successive sufficient
//! assignments for that guard. Only replayed positive answers are conclusive.
//! Trace modes check every prefix of a partial input pattern.
#[path = "temporal_cone/guard.rs"]
mod guard;
#[path = "temporal_cone/trace.rs"]
mod trace;

use aig::Aig;
use anyhow::{Result, ensure};
use giputils::hash::GHashMap;
use logicrs::{Lit, Var, satif::Satif};
use std::{env, fs, time::Instant};

#[derive(Default)]
struct Circuit {
    leaves: usize,
    gates: Vec<[Lit; 2]>,
    unique: GHashMap<[Lit; 2], Lit>,
}

impl Circuit {
    fn and(&mut self, mut a: Lit, mut b: Lit) -> Lit {
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        if a == Lit::FALSE || a == !b {
            return Lit::FALSE;
        }
        if a == Lit::TRUE || a == b {
            return b;
        }
        *self.unique.entry([a, b]).or_insert_with(|| {
            assert!(self.leaves + self.gates.len() + 1 < (1usize << 31) - 1);
            self.gates.push([a, b]);
            Var::new(self.leaves + self.gates.len()).lit()
        })
    }
}

#[derive(Debug, PartialEq)]
struct Frame {
    inputs: Vec<Lit>,
    constraints: Vec<Lit>,
    bad: Lit,
}

struct Unroll<'a> {
    aig: &'a Aig,
    target: Lit,
    pins: &'a [Lit],
    next: Vec<Lit>,
    rows: Vec<Vec<Lit>>,
    work: Vec<(usize, Var)>,
    touched: Vec<usize>,
    facts: Option<trace::Facts>,
}

impl<'a> Unroll<'a> {
    fn new(aig: &'a Aig) -> Self {
        let mut next = vec![Lit::NONE; aig.num_nodes() as usize];
        for latch in &aig.latchs {
            next[usize::from(latch.input)] = latch.next;
        }
        Self {
            aig,
            target: aig.bads[0],
            pins: &[],
            next,
            rows: vec![],
            work: vec![],
            touched: vec![],
            facts: None,
        }
    }

    fn value(&self, t: usize, l: Lit) -> Lit {
        let x = self.rows[t][usize::from(l.var())];
        if x.is_none() {
            x
        } else {
            let value = x.not_if(!l.polarity());
            self.facts.as_ref().map_or(value, |f| f.read(value))
        }
    }

    // A latch at t is just its driver at t-1. Revisit a node only after
    // the next missing dependency is ready. Stop at a controlling zero.
    fn resolve(&mut self, d: &mut Circuit, t: usize, root: Lit) -> Lit {
        self.work.push((t, root.var()));
        while let Some(&(k, v)) = self.work.last() {
            let j = usize::from(v);
            if !self.rows[k][j].is_none() {
                self.work.pop();
                continue;
            }
            let driver = self.next[j];
            let x = if !driver.is_none() {
                let val = self.value(k - 1, driver);
                if val.is_none() {
                    self.work.push((k - 1, driver.var()));
                    continue;
                }
                val
            } else {
                let (a, b) = self.aig.nodes[*v].fanin();
                let left = self.value(k, a);
                if left.is_none() {
                    self.work.push((k, a.var()));
                    continue;
                }
                if left == Lit::FALSE {
                    Lit::FALSE
                } else {
                    let right = self.value(k, b);
                    if right.is_none() {
                        self.work.push((k, b.var()));
                        continue;
                    }
                    d.and(left, right)
                }
            };
            if k == t && driver.is_none() {
                self.touched.push(j);
            }
            self.rows[k][j] = x;
            self.work.pop();
        }
        self.value(t, root)
    }

    fn run(mut self, d: &mut Circuit, last: usize, eager: bool) -> Vec<Frame> {
        let a = self.aig;
        let mut frames = Vec::new();
        for k in 0..=last {
            let start = a.latchs.len() + k * a.inputs.len();
            let mut row = vec![Lit::NONE; a.num_nodes() as usize];
            row[0] = Lit::FALSE;
            for (j, &v) in a.inputs.iter().enumerate() {
                row[usize::from(v)] = Var::new(start + 1 + j).lit();
            }
            if k == 0 {
                for (j, latch) in a.latchs.iter().enumerate() {
                    row[usize::from(latch.input)] = latch.init.unwrap_or(Var::new(j + 1).lit());
                }
            }
            // Guard search fixes original leaves, never internal gates.
            if !self.pins.is_empty() {
                if k == 0 {
                    for (j, latch) in a.latchs.iter().enumerate() {
                        if latch.init.is_none() && !self.pins[j].is_none() {
                            row[usize::from(latch.input)] = self.pins[j];
                        }
                    }
                }
                for (j, &v) in a.inputs.iter().enumerate() {
                    let pin = self.pins[start + j];
                    if !pin.is_none() {
                        row[usize::from(v)] = pin;
                    }
                }
            }
            self.rows.push(row);
            self.touched.clear();
            loop {
                if eager {
                    if k > 0 {
                        for latch in &a.latchs {
                            self.rows[k][usize::from(latch.input)] = self.value(k - 1, latch.next);
                        }
                    }
                    for j in a.nodes_range() {
                        let node = a.nodes[j];
                        if node.is_and() {
                            let (x, y) = node.fanin();
                            self.rows[k][j as usize] = d.and(self.value(k, x), self.value(k, y));
                        }
                    }
                }
                let constraints = a
                    .constraints
                    .iter()
                    .map(|&l| self.resolve(d, k, l))
                    .collect::<Vec<_>>();
                let mut changed = false;
                for &c in &constraints {
                    let j = usize::from(c.var());
                    if j > start && j <= start + a.inputs.len() {
                        let v = usize::from(a.inputs[j - start - 1]);
                        if self.rows[k][v].try_constant().is_none() {
                            self.rows[k][v] = Lit::constant(c.polarity());
                            changed = true;
                        }
                    }
                }
                if !changed {
                    if let Some(facts) = &mut self.facts {
                        facts.assume(d, &constraints);
                    }
                    let bad = self.resolve(d, k, self.target);
                    let inputs = a
                        .inputs
                        .iter()
                        .map(|&v| self.rows[k][usize::from(v)])
                        .collect();
                    frames.push(Frame {
                        inputs,
                        constraints,
                        bad,
                    });
                    break;
                }
                // Inputs are fresh per frame. No older frame or current
                // latch depends on them, only gates in the current row.
                // An eager sweep overwrites every gate anyway.
                for j in self.touched.drain(..) {
                    self.rows[k][j] = Lit::NONE;
                }
            }
        }
        frames
    }
}

// !(c & !t) & !(!c & !e) = if c { t } else { e }. Either child
// may also have other uses, which the backwards walk marks separately.
fn mux(d: &Circuit, j: usize) -> Option<[Lit; 3]> {
    let [x, y] = d.gates[j - d.leaves - 1];
    let args = |l: Lit| {
        let i = usize::from(l.var());
        (!l.polarity() && i > d.leaves).then(|| d.gates[i - d.leaves - 1])
    };
    let a = args(x)?;
    let b = args(y)?;
    for i in 0..2 {
        for k in 0..2 {
            if a[i] == !b[k] {
                return Some([a[i], !a[1 - i], !b[1 - k]]);
            }
        }
    }
    None
}

struct Encoding {
    used: Vec<bool>,
    compact: bool,
}

impl Encoding {
    fn new(d: &Circuit, frames: &[Frame], compact: bool) -> Self {
        let mut used = vec![false; d.leaves + d.gates.len() + 1];
        used[usize::from(frames.last().unwrap().bad.var())] = true;
        for frame in frames {
            for &l in &frame.constraints {
                used[usize::from(l.var())] = true;
            }
        }
        for (i, &[x, y]) in d.gates.iter().enumerate().rev() {
            let j = d.leaves + 1 + i;
            if !used[j] {
                continue;
            }
            if compact && let Some(args) = mux(d, j) {
                for l in args {
                    used[usize::from(l.var())] = true;
                }
            } else {
                used[usize::from(x.var())] = true;
                used[usize::from(y.var())] = true;
            }
        }
        Self { used, compact }
    }
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().collect();
    ensure!(
        matches!(args.len(), 4..=7 | 10),
        "usage: temporal_cone MODEL LAST eager|demand|verify [CONFLICTS [cadical|kissat [and|mux [GUARD_VAR FRAME TRIALS]]]] or MODEL LAST trace|trace-units CONFLICTS FILE"
    );
    let last: usize = args[2].parse()?;
    let mode = &args[3];
    ensure!(
        matches!(
            mode.as_str(),
            "eager" | "demand" | "verify" | "trace" | "trace-units"
        ),
        "unexpected expansion mode"
    );
    let t = Instant::now();
    let aig = Aig::read_aiger(&fs::read(&args[1])?)?;
    ensure!(
        aig.bads.len() == 1 && aig.justice.is_empty() && aig.fairness.is_empty(),
        "expected a single safety property"
    );
    ensure!(
        last < (1usize << 31) / aig.num_nodes() as usize,
        "unrolling too large"
    );
    let mut d = Circuit {
        leaves: aig.latchs.len() + (last + 1) * aig.inputs.len(),
        ..Default::default()
    };
    if matches!(mode.as_str(), "trace" | "trace-units") {
        ensure!(
            args.len() == 6,
            "expected MODEL LAST trace|trace-units CONFLICTS FILE"
        );
        let limit = args[4].parse()?;
        ensure!(limit > 0, "expected a positive conflict limit");
        let pattern = fs::read_to_string(&args[5])?;
        let pins = trace::pins(&aig, last, &pattern)?;
        let result = trace::search(&aig, &mut d, last, &pins, limit, mode == "trace-units")?;
        let outcome = match result {
            Some(true) => "replayed counterexample",
            Some(false) => "no bad prefix matching pattern",
            None => "inconclusive",
        };
        println!("trace {outcome} seconds {:.6}", t.elapsed().as_secs_f64());
        return Ok(());
    }
    let compact = match args.get(6).map(String::as_str).unwrap_or("and") {
        "and" => false,
        "mux" => true,
        _ => anyhow::bail!("expected and or mux"),
    };
    if args.len() == 10 {
        ensure!(
            mode == "demand" && args[5] == "cadical",
            "guard search uses demand and cadical"
        );
        let gate: i32 = args[7].parse()?;
        let frame = args[8].parse()?;
        let trials = args[9].parse()?;
        let limit = args[4].parse()?;
        ensure!(
            gate != 0 && gate.unsigned_abs() < aig.num_nodes() && frame <= last,
            "invalid guard"
        );
        ensure!(limit > 0 && trials > 0, "expected positive limits");
        let guard = Var::new(gate.unsigned_abs() as usize)
            .lit()
            .not_if(gate < 0);
        let search = guard::Search {
            last,
            guard,
            frame,
            limit,
            compact,
            trials,
        };
        let found = search.run(&aig, t)?;
        println!(
            "guard search {} seconds {:.6}",
            if found {
                "replayed counterexample"
            } else {
                "inconclusive"
            },
            t.elapsed().as_secs_f64()
        );
        return Ok(());
    }
    let frames = Unroll::new(&aig).run(&mut d, last, mode == "eager");
    let encoding = Encoding::new(&d, &frames, compact);
    println!(
        "{} gates {} live {} seconds {:.6}",
        mode,
        d.gates.len(),
        encoding.used[d.leaves + 1..].iter().filter(|x| **x).count(),
        t.elapsed().as_secs_f64()
    );
    if mode == "verify" {
        let other = Unroll::new(&aig).run(&mut d, last, true);
        ensure!(frames == other, "expansions differ");
        println!("matched all {} frames", frames.len());
    }
    if let Some(limit) = args.get(4) {
        let limit: i32 = limit.parse()?;
        ensure!(limit > 0, "expected a positive conflict limit");
        let result = match args.get(5).map(String::as_str).unwrap_or("cadical") {
            "cadical" => solve(
                &aig,
                &d,
                &frames,
                &encoding,
                limit,
                t,
                cadical::CaDiCaL::new(),
            )?,
            "kissat" => solve(
                &aig,
                &d,
                &frames,
                &encoding,
                limit,
                t,
                kissat::Kissat::new(),
            )?,
            _ => anyhow::bail!("expected cadical or kissat"),
        };
        println!(
            "bad at {last} {result:?} seconds {:.6}",
            t.elapsed().as_secs_f64()
        );
    }
    Ok(())
}

trait Bounded: Satif {
    fn query(&mut self, target: Lit, conflicts: i32) -> Option<bool>;
}

impl Bounded for cadical::CaDiCaL {
    fn query(&mut self, target: Lit, conflicts: i32) -> Option<bool> {
        self.solve_limited(&[target], conflicts)
    }
}

impl Bounded for kissat::Kissat {
    fn query(&mut self, target: Lit, conflicts: i32) -> Option<bool> {
        self.add_clause(&[target]);
        self.solve_bounded(conflicts as u32, || false)
    }
}

fn load(d: &Circuit, frames: &[Frame], encoding: &Encoding, sat: &mut impl Satif) -> Vec<Lit> {
    sat.new_var();
    sat.add_clause(&[Lit::TRUE]);
    let used = &encoding.used;
    let compact = encoding.compact;
    let (mut xors, mut selectors, mut ands) = (0usize, 0usize, 0usize);
    let mut map = vec![Lit::FALSE; used.len()];
    let read = |map: &[Lit], x: Lit| map[usize::from(x.var())].not_if(!x.polarity());
    for j in 1..used.len() {
        if !used[j] {
            continue;
        }
        let z = sat.new_var().lit();
        map[j] = z;
        if j > d.leaves {
            if compact && let Some(m) = mux(d, j) {
                let [c, t, e] = m.map(|l| read(&map, l));
                sat.add_clause(&[!z, !c, t]);
                sat.add_clause(&[!z, c, e]);
                sat.add_clause(&[z, !c, !t]);
                sat.add_clause(&[z, c, !e]);
                // Equal arms determine z even before c is assigned.
                if t != !e {
                    sat.add_clause(&[!z, t, e]);
                    sat.add_clause(&[z, !t, !e]);
                    selectors += 1;
                } else {
                    xors += 1;
                }
                continue;
            }
            ands += 1;
            let [x, y] = d.gates[j - d.leaves - 1].map(|l| read(&map, l));
            sat.add_clause(&[!z, x]);
            sat.add_clause(&[!z, y]);
            sat.add_clause(&[z, !x, !y]);
        }
    }
    for f in frames {
        for &c in &f.constraints {
            sat.add_clause(&[read(&map, c)]);
        }
    }
    println!(
        "xor {xors} mux {selectors} and {ands} gate_clauses {} vars {}",
        4 * xors + 6 * selectors + 3 * ands,
        sat.num_var()
    );
    map
}

fn solve(
    aig: &Aig,
    d: &Circuit,
    frames: &[Frame],
    encoding: &Encoding,
    limit: i32,
    t: Instant,
    mut sat: impl Bounded,
) -> Result<Option<bool>> {
    let map = load(d, frames, encoding, &mut sat);
    let read = |map: &[Lit], x: Lit| map[usize::from(x.var())].not_if(!x.polarity());
    let target = read(&map, frames.last().unwrap().bad);
    println!("loaded {:.6}", t.elapsed().as_secs_f64());
    let result = sat.query(target, limit);

    if result == Some(true) {
        // Provide arbitrary values only for leaves outside the cone. Validate
        // the resulting complete trace on the original gates and all constraints.
        let value = |x| sat.sat_value(read(&map, x)).unwrap_or(false);
        let initial = aig
            .latchs
            .iter()
            .enumerate()
            .map(|(i, l)| {
                l.init.map_or_else(
                    || value(Var::new(i + 1).lit()),
                    |x| x.try_constant().unwrap(),
                )
            })
            .collect::<Vec<_>>();
        let inputs = frames
            .iter()
            .map(|f| f.inputs.iter().map(|&x| value(x)).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        ensure!(
            replay(aig, &initial, &inputs) == Some(true),
            "bad trace failed simulation"
        );
    }
    Ok(result)
}

// A rejected constraint means the path is inadmissible, even if bad is true.
fn replay(a: &Aig, initial: &[bool], inputs: &[Vec<bool>]) -> Option<bool> {
    replay_from(a, initial, inputs, inputs.len().saturating_sub(1))
}

fn replay_from(a: &Aig, initial: &[bool], inputs: &[Vec<bool>], first: usize) -> Option<bool> {
    let read = |row: &[bool], x: Lit| row[usize::from(x.var())] ^ !x.polarity();
    let mut state = initial.to_vec();
    let mut row = vec![false; a.num_nodes() as usize];
    for (k, values) in inputs.iter().enumerate() {
        for (&v, &x) in a.inputs.iter().zip(values) {
            row[usize::from(v)] = x;
        }
        for (r, &x) in a.latchs.iter().zip(&state) {
            row[usize::from(r.input)] = x;
        }
        for j in a.nodes_range() {
            let n = a.nodes[j];
            if n.is_and() {
                row[j as usize] = read(&row, n.fanin0) && read(&row, n.fanin1);
            }
        }
        if a.constraints.iter().any(|&l| !read(&row, l)) {
            return None;
        }
        if k >= first && read(&row, a.bads[0]) {
            return Some(true);
        }
        if k + 1 == inputs.len() {
            return Some(false);
        }
        for (r, x) in a.latchs.iter().zip(&mut state) {
            *x = read(&row, r.next);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(a: &Aig, last: usize) {
        let leaves = a.latchs.len() + a.inputs.len() * (last + 1);
        let mut d = Circuit {
            leaves,
            ..Default::default()
        };
        let f = Unroll::new(a).run(&mut d, last, false);
        let other = Unroll::new(a).run(&mut d, last, true);
        assert_eq!(f, other);
        let read = |bits: &[bool], l: Lit| bits[usize::from(l.var())] ^ !l.polarity();
        let mut reachable = false;
        for mask in 0..1usize << leaves {
            let mut values = vec![false];
            values.extend((0..leaves).map(|j| mask >> j & 1 != 0));
            for &[x, y] in &d.gates {
                values.push(read(&values, x) && read(&values, y));
            }
            let initial = a
                .latchs
                .iter()
                .enumerate()
                .map(|(i, r)| r.init.map(|l| read(&values, l)).unwrap_or(values[i + 1]))
                .collect::<Vec<_>>();
            let inputs = (0..=last)
                .map(|k| {
                    let start = 1 + a.latchs.len() + k * a.inputs.len();
                    values[start..start + a.inputs.len()].to_vec()
                })
                .collect::<Vec<_>>();
            let raw = replay(a, &initial, &inputs);
            let valid = f.iter().zip(&inputs).all(|(step, row)| {
                step.constraints.iter().all(|&l| read(&values, l))
                    && step
                        .inputs
                        .iter()
                        .zip(row)
                        .all(|(&l, &b)| read(&values, l) == b)
            });
            assert_eq!(raw, valid.then(|| read(&values, f[last].bad)));
            reachable |= raw == Some(true);
        }
        for compact in [false, true] {
            let encoding = Encoding::new(&d, &f, compact);
            assert_eq!(
                solve(
                    a,
                    &d,
                    &f,
                    &encoding,
                    1000,
                    Instant::now(),
                    cadical::CaDiCaL::new()
                )
                .unwrap(),
                Some(reachable)
            );
            assert_eq!(
                solve(
                    a,
                    &d,
                    &f,
                    &encoding,
                    1000,
                    Instant::now(),
                    kissat::Kissat::new()
                )
                .unwrap(),
                Some(reachable)
            );
        }
    }

    #[test]
    fn mux_cover_keeps_shared_children_and_checks_both_output_signs() {
        // Use unconstrained reset bits so input substitution does not
        // simplify the selector away before encoding.
        for xor in [false, true] {
            let mut a = Aig::new();
            let c = a.new_latch(Lit::FALSE, None).lit();
            let x = a.new_latch(Lit::FALSE, None).lit();
            let y = a.new_latch(Lit::FALSE, None).lit();
            let left = a.trivial_new_and_node(c, !x);
            let right = a.trivial_new_and_node(!c, if xor { x } else { !y });
            let z = a.trivial_new_and_node(!left, !right);
            for mask in 0..8 {
                let [sel, t, e] = [1, 2, 4].map(|bit| mask & bit != 0);
                a.constraints = vec![
                    c.not_if(!sel),
                    x.not_if(!t),
                    y.not_if(!e),
                    left.not_if(!sel || t),
                ];
                for target in [z, !z] {
                    a.bads = vec![target];
                    check(&a, 0);
                }
            }
            let mut d = Circuit {
                leaves: 3,
                ..Default::default()
            };
            let f = Unroll::new(&a).run(&mut d, 0, false);
            let enc = Encoding::new(&d, &f, true);
            assert_eq!(enc.used[4..].iter().filter(|&&x| x).count(), 2);
        }
    }

    #[test]
    fn forced_input_recomputes_dependent_constraints() {
        let mut a = Aig::new();
        let x = a.new_input().lit();
        let y = a.new_input().lit();
        let prev = a.new_latch(!y, Some(Lit::TRUE)).lit();
        let enabled = a.new_and_node(x, !y);
        let guard = a.new_or_node(!prev, enabled);
        a.constraints.extend([guard, x]);
        a.bads.push(prev);
        for k in 0..4 {
            check(&a, k);
        }
        a.constraints.push(!x);
        check(&a, 2);
    }

    #[test]
    fn deferred_latches_preserve_unknown_reset_and_negations() {
        let mut a = Aig::new();
        let x = a.new_input().lit();
        let y = a.new_input().lit();
        let q = a.new_latch(!x, None).lit();
        let r = a.new_latch(!q, Some(Lit::FALSE)).lit();
        let next = a.new_and_node(y, !r);
        a.latchs[0].next = !next;
        let c = a.new_or_node(!y, q);
        a.constraints.push(c);
        let bad = a.new_and_node(!q, r);
        a.bads.push(bad);
        for k in 0..4 {
            check(&a, k);
        }
    }

    #[test]
    fn stack_handles_deep_gates_and_skips_unused_layers() {
        let mut a = Aig::new();
        let x = a.new_input().lit();
        let y = a.new_input().lit();
        let mut gate = x;
        for _ in 0..50_000 {
            gate = a.trivial_new_and_node(!gate, y);
        }
        let mut d = Circuit {
            leaves: 2,
            ..Default::default()
        };
        a.bads.push(x);
        Unroll::new(&a).run(&mut d, 0, false);
        assert!(d.gates.is_empty());
        a.bads[0] = gate;
        check(&a, 0);
    }
}
