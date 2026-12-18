//! One-step AIG implications. Each line on stdin contains AIGER literals
//! "hypotheses => conclusions". Both sides are conjunctions. No initial
//! conditions, transitions or constraints are assumed implicitly.
#[path = "product_bounds/recognize.rs"]
mod recognize;
use aig::Aig;
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};
use recognize::Product;
use std::{env, fs, io, time::Instant};

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Exact,
    Split,
    Interval,
    Bounds,
    Hybrid,
}

struct Circuit<'a> {
    aig: &'a Aig,
    users: Vec<Vec<usize>>,
    products: Vec<Product>,
    probes: Vec<usize>,
    mode: Mode,
}
impl<'a> Circuit<'a> {
    fn new(aig: &'a Aig, mode: Mode) -> Self {
        let size = aig.num_nodes() as usize;
        let mut users = vec![vec![]; size];
        for i in 1..size {
            let n = aig.nodes[i];
            if n.is_and() {
                for l in [n.fanin0, n.fanin1] {
                    assert!(index(l) < i, "expected topological AIGER order");
                    users[index(l)].push(i);
                }
            }
        }
        let products = recognize::recognize(aig);
        let probes = users
            .iter()
            .enumerate()
            .filter_map(|(i, v)| (v.len() >= 5).then_some(i))
            .collect();
        Self {
            aig,
            users,
            products,
            probes,
            mode,
        }
    }
}

fn index(l: Lit) -> usize {
    usize::from(l.var())
}
struct Facts {
    values: Vec<Option<bool>>,
    trail: Vec<usize>,
    head: usize,
}
type Conflict = ();
impl Facts {
    fn value(&self, l: Lit) -> Option<bool> {
        self.values[index(l)].map(|x| x == l.polarity())
    }
    fn set(&mut self, l: Lit) -> Result<(), Conflict> {
        match self.value(l) {
            Some(false) => return Err(()),
            Some(true) => (),
            None => {
                self.values[index(l)] = Some(l.polarity());
                self.trail.push(index(l));
            }
        }
        Ok(())
    }
    fn gate(&mut self, aig: &Aig, i: usize) -> Result<(), Conflict> {
        let n = aig.nodes[i];
        if !n.is_and() {
            return Ok(());
        }
        let (x, y, z) = (n.fanin0, n.fanin1, Var::new(i).lit());
        match (self.value(x), self.value(y), self.value(z)) {
            (_, _, Some(true)) => {
                self.set(x)?;
                self.set(y)
            }
            (Some(false), _, _) | (_, Some(false), _) => self.set(!z),
            (Some(true), Some(true), _) => self.set(z),
            (Some(true), _, Some(false)) => self.set(!y),
            (_, Some(true), Some(false)) => self.set(!x),
            _ => Ok(()),
        }
    }
    fn propagate(&mut self, c: &Circuit) -> Result<(), Conflict> {
        self.bounded(c, usize::MAX)
    }
    fn bounded(&mut self, c: &Circuit, limit: usize) -> Result<(), Conflict> {
        let end = self.head.saturating_add(limit);
        while self.head < self.trail.len() && self.head < end {
            let i = self.trail[self.head];
            self.head += 1;
            self.gate(c.aig, i)?;
            for &j in &c.users[i] {
                self.gate(c.aig, j)?;
            }
        }
        Ok(())
    }

    fn failed(&mut self, c: &Circuit, l: Lit) -> bool {
        let save = self.trail.len();
        debug_assert_eq!(save, self.head);
        let failed = self.set(l).and_then(|_| self.propagate(c)).is_err();
        self.rollback(save);
        failed
    }
    fn rollback(&mut self, save: usize) {
        for i in self.trail.drain(save..) {
            self.values[i] = None;
        }
        self.head = save;
    }
    // Look ahead on a high-fanout signal. A short trail is incomplete,
    // but every implication on it is valid under that branch.
    fn split(&mut self, c: &Circuit, l: Lit) -> Result<(), Conflict> {
        let save = self.head;
        debug_assert_eq!(save, self.trail.len());
        if self.set(l).and_then(|_| self.bounded(c, 128)).is_err() {
            self.rollback(save);
            self.set(!l)?;
        } else {
            let mut facts: Vec<_> = self.trail[save..]
                .iter()
                .map(|&i| Var::new(i).lit().not_if(!self.values[i].unwrap()))
                .collect();
            self.rollback(save);
            let conflict = self.set(!l).and_then(|_| self.bounded(c, 128)).is_err();
            if !conflict {
                facts.retain(|&x| self.value(x) == Some(true));
            }
            self.rollback(save);
            for x in facts {
                self.set(x)?;
            }
        }
        self.propagate(c)
    }
    fn products(&mut self, c: &Circuit) -> Result<(), Conflict> {
        self.propagate(c)?;
        if c.mode == Mode::Split {
            return Ok(());
        }
        loop {
            let before = self.trail.len();
            for p in &c.products {
                let (lo, hi) = p.bounds(|l| self.value(l));
                for (i, &l) in p.bits.iter().enumerate().rev() {
                    if lo >> i != hi >> i {
                        break;
                    }
                    self.set(l.not_if((lo >> i) & 1 == 0))?;
                }
            }
            if self.trail.len() == before {
                return Ok(());
            }
            self.propagate(c)?;
        }
    }
}

#[derive(Default)]
struct Schedule {
    useful: Vec<usize>,
}
impl Schedule {
    fn prove(
        &mut self,
        c: &Circuit,
        assume: &mut Vec<Lit>,
        goal: &[Lit],
    ) -> Result<bool, Conflict> {
        let mut f = Facts {
            values: vec![None; c.users.len()],
            trail: vec![],
            head: 0,
        };
        for &l in assume.iter().chain([&Lit::TRUE]) {
            f.set(l)?;
        }
        f.products(c)?;
        let done = |f: &Facts| goal.iter().all(|&l| f.value(l) == Some(true));
        if done(&f) || c.mode == Mode::Interval {
            return Ok(done(&f));
        }
        // Reuse only the choice of split variables. Every fact must be
        // re-established under the current hypotheses.
        let mut useful = vec![];
        for probes in [&self.useful, &self.useful, &c.probes, &c.probes, &c.probes] {
            let before = f.trail.len();
            for &i in probes {
                if f.values[i].is_some() {
                    continue;
                }
                let save = f.trail.len();
                f.split(c, Var::new(i).lit())?;
                if f.trail.len() != save {
                    useful.push(i);
                }
            }
            for p in &c.products {
                for word in [&p.a, &p.b] {
                    for &l in word.iter().rev().take(24) {
                        if f.value(l).is_some() {
                            continue;
                        }
                        if f.failed(c, !l) {
                            f.set(l)?;
                        } else if f.failed(c, l) {
                            f.set(!l)?;
                        } else {
                            break;
                        }
                        f.propagate(c)?;
                    }
                }
            }
            if f.trail.len() != before {
                f.products(c)?;
                if done(&f) {
                    break;
                }
            }
        }
        useful.sort_unstable();
        useful.dedup();
        self.useful = useful;
        if c.mode == Mode::Hybrid && !done(&f) {
            // Scope all derived facts to this single SAT call.
            for p in &c.products {
                for &l in &p.bits {
                    if let Some(b) = f.value(l) {
                        assume.push(l.not_if(!b));
                    }
                }
            }
        }
        Ok(done(&f))
    }
}

// Keep the original CNF across queries. A fresh selector activates only
// this query's disjunction of negated goal literals.
fn exact(aig: &Aig) -> CaDiCaL {
    let mut sat = CaDiCaL::without_inprocessing();
    sat.reserve(Var::new(aig.num_nodes() as usize - 1));
    sat.add_clause(&[Lit::TRUE]);
    for i in 1..aig.num_nodes() as usize {
        let n = aig.nodes[i];
        if n.is_and() {
            let (x, y, z) = (n.fanin0, n.fanin1, Var::new(i).lit());
            sat.add_clause(&[!x, !y, z]);
            sat.add_clause(&[x, !z]);
            sat.add_clause(&[y, !z]);
        }
    }
    sat
}
fn query(sat: &mut CaDiCaL, mut assume: Vec<Lit>, goal: &[Lit], limit: i32) -> Option<bool> {
    let enable = sat.new_var().lit();
    let mut clause: Vec<_> = goal.iter().map(|&l| !l).collect();
    clause.push(!enable);
    sat.add_clause(&clause);
    assume.push(enable);
    let result = sat.solve_limited(&assume, limit);
    sat.add_clause(&[!enable]);
    result
}
fn main() {
    let mut args = env::args().skip(1);
    let path = args.next().expect("MODEL MODE [CONFLICTS]");
    let mode = match args.next().as_deref() {
        Some("exact") => Mode::Exact,
        Some("hybrid") => Mode::Hybrid,
        Some("split") => Mode::Split,
        Some("interval") => Mode::Interval,
        Some("bounds") => Mode::Bounds,
        _ => panic!("expected exact, split, interval, bounds or hybrid"),
    };
    let limit = args.next().map_or(1500, |s| s.parse().unwrap());
    let start = Instant::now();
    let bytes = fs::read(path).unwrap();
    assert!(
        bytes.starts_with(b"aig "),
        "binary AIGER is required to preserve literal IDs"
    );
    let aig = Aig::read_aiger(&bytes).unwrap();
    let circuit = (mode != Mode::Exact).then(|| Circuit::new(&aig, mode));
    let mut sat = (matches!(mode, Mode::Exact | Mode::Hybrid)).then(|| exact(&aig));
    let mut schedule = Schedule::default();
    eprintln!(
        "products={} setup_ms={:.3}",
        circuit.as_ref().map_or(0, |c| c.products.len()),
        start.elapsed().as_secs_f64() * 1e3
    );
    let parse = |s: &str| {
        s.split_whitespace()
            .map(|w| {
                let raw = w.parse::<u32>().unwrap();
                assert!(raw / 2 < aig.num_nodes());
                Lit::new(Var::new((raw / 2) as usize), raw & 1 == 0)
            })
            .collect::<Vec<_>>()
    };
    println!("query,result,ms");
    for (j, line) in io::stdin().lines().enumerate() {
        let line = line.unwrap();
        let (a, b) = line
            .split_once("=>")
            .expect("expected assumptions => goals");
        let (mut a, b) = (parse(a), parse(b));
        let start = Instant::now();
        let result = match circuit.as_ref().map(|c| schedule.prove(c, &mut a, &b)) {
            Some(Ok(true)) => "proved",
            Some(Err(())) => "vacuous",
            Some(Ok(false)) if sat.is_none() => "open",
            _ => match query(sat.as_mut().unwrap(), a, &b, limit) {
                Some(false) => "proved",
                Some(true) => "counterexample",
                None => "limit",
            },
        };
        println!("{j},{result},{:.3}", start.elapsed().as_secs_f64() * 1e3);
    }
}

#[cfg(test)]
#[path = "product_bounds/tests.rs"]
mod tests;
