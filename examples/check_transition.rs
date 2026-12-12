//! Optional certificate checker for very large combinational transition miters.
//! The model and proof supply untrusted rewrite hints. The conclusion is
//! obtained from the single output of the *actual* Certifaiger obligation.
//! A missed match means "unknown", never "invalid" or "verified".
use aig::Aig;
use logicrs::Lit;
use std::{collections::HashMap, env, fs, path::Path};

// Use AIGER literal numbering (0=false, 1=true, low bit is negation).
type Edge = u32;
fn idx(l: Edge) -> usize {
    (l / 2) as usize
}
fn lookup(m: &[Edge], l: Edge) -> Edge {
    m[idx(l)] ^ (l & 1)
}
fn encode(l: Lit) -> Edge {
    *l.var() * 2 + u32::from(!l.polarity())
}

struct Hint {
    witness: Edge,
    original: Edge,
    cut: Vec<Edge>,
}

// Predict the last node of the sum of products for each recognized gate.
// The hints need not be correct or complete. Check each one below.
fn hints(mut model: Aig, mut last: u32) -> Vec<Hint> {
    model.comb_simplify();
    let (model, coi) = model.coi_simplify();
    let (cnf, map) = model.cnf_compact();
    let mut original = vec![0; cnf.num_var()];
    for (i, v) in coi.iter().enumerate() {
        if !v.is_none() && !map[**v].is_constant() {
            original[usize::from(map[**v])] = i as u32 * 2;
        }
    }
    let mut w = vec![0; cnf.num_var()];
    for (i, e) in model
        .inputs
        .iter()
        .chain(model.latchs.iter().map(|l| &l.input))
        .enumerate()
    {
        w[usize::from(map[**e])] = 2 * (i as u32 + 1);
    }
    let mut join = |args: &[Edge]| match args {
        [] => 1,
        [a] => *a,
        _ => {
            last += args.len() as u32 - 1;
            last * 2
        }
    };
    let mut out = vec![];
    for (v, cs) in cnf.iter().skip(1) {
        if cs.is_empty() {
            continue;
        }
        let mut cut = vec![];
        let mut terms = vec![];
        for c in cs {
            let (&result, args) = c.as_slice().split_last().unwrap();
            if result.polarity() {
                let term: Vec<_> = args
                    .iter()
                    .map(|l| {
                        cut.push(original[usize::from(l.var())]);
                        lookup(&w, encode(*l)) ^ 1
                    })
                    .collect();
                terms.push(join(&term) ^ 1);
            }
        }
        let witness = join(&terms) ^ 1;
        w[usize::from(v)] = witness;
        cut.sort_unstable();
        cut.dedup();
        out.push(Hint {
            witness,
            original: original[usize::from(v)],
            cut,
        });
    }
    out
}

#[derive(Default)]
struct Dag {
    inputs: usize,
    nodes: Vec<[Edge; 2]>,
    pairs: HashMap<[Edge; 2], Edge>,
    equal: Vec<(Edge, Edge)>,
}
impl Dag {
    fn new(inputs: usize) -> Self {
        Self {
            inputs,
            nodes: vec![[0, 0]; inputs + 1],
            ..Self::default()
        }
    }
    fn and(&mut self, mut args: [Edge; 2]) -> Edge {
        args.sort_unstable();
        let [a, b] = args;
        if a == 0 || a ^ 1 == b {
            return 0;
        }
        if a == 1 || a == b {
            return b;
        }
        *self.pairs.entry(args).or_insert_with(|| {
            let edge = 2 * u32::try_from(self.nodes.len()).unwrap();
            self.nodes.push(args);
            edge
        })
    }
    fn xor_args(&self, x: Edge) -> Option<[Edge; 2]> {
        if idx(x) <= self.inputs {
            return None;
        }
        let [a, b] = self.nodes[idx(x)];
        if a & b & 1 == 0 || idx(a) <= self.inputs || idx(b) <= self.inputs {
            return None;
        }
        let [p, q] = self.nodes[idx(a)];
        (self.nodes[idx(b)] == [p ^ 1, q ^ 1]).then_some([p, q])
    }
    // Recognize (p XOR (p XOR q)) up to complemented edges. This
    // reduction is useful when resolution removes a dependency.
    fn cancel(&self, x: Edge) -> Option<Edge> {
        let [a, b] = self.xor_args(x)?;
        let [p, q] = self.xor_args(b)?;
        let neg = (a ^ b ^ x) & 1;
        if idx(p) == idx(a) {
            Some(q ^ neg ^ (p & 1))
        } else if idx(q) == idx(a) {
            Some(p ^ neg ^ (q & 1))
        } else {
            None
        }
    }
    fn merge(&mut self, l: Edge, r: Edge) {
        if l != r && idx(l) > self.inputs {
            self.equal.push((l, r));
            self.pairs.insert(self.nodes[idx(l)], r ^ (l & 1));
        }
    }
    fn value(&self, x: Edge, cut: &[usize], fuel: &mut u32) -> Option<u64> {
        const BITS: [u64; 6] = [
            0xaaaaaaaaaaaaaaaa,
            0xcccccccccccccccc,
            0xf0f0f0f0f0f0f0f0,
            0xff00ff00ff00ff00,
            0xffff0000ffff0000,
            0xffffffff00000000,
        ];
        let inv = if x & 1 == 0 { 0 } else { u64::MAX };
        if x < 2 {
            return Some(inv);
        }
        if let Some(k) = cut.iter().position(|&v| v == idx(x)) {
            return Some(BITS[k] ^ inv);
        }
        if *fuel == 0 || idx(x) <= self.inputs {
            return None;
        }
        *fuel -= 1;
        let [a, b] = self.nodes[idx(x)];
        Some((self.value(a, cut, fuel)? & self.value(b, cut, fuel)?) ^ inv)
    }
    fn equivalent(&self, x: Edge, y: Edge, leaves: &[usize]) -> bool {
        if leaves.len() > 6 {
            return false;
        }
        // A proposed cut may contain both a signal and its children.
        // Trying subsets can expose a dependence. Uncovered inputs
        // make the evaluation inconclusive for that cut.
        let mut cut = Vec::with_capacity(6);
        for mask in (0..1 << leaves.len()).rev() {
            cut.clear();
            for (i, &v) in leaves.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    cut.push(v)
                }
            }
            let mut fuel = 90;
            if let Some(a) = self.value(x, &cut, &mut fuel)
                && self.value(y, &cut, &mut fuel) == Some(a)
            {
                return true;
            }
        }
        false
    }
    // Rebuild in topological order so a newly verified identity also
    // applies to older parents of the two equivalent nodes.
    fn rebuild(&mut self) {
        let mut rep: Vec<_> = (0..self.nodes.len() as u32).map(|i| 2 * i).collect();
        for (x, y) in self.equal.drain(..) {
            let find = |mut l| {
                while lookup(&rep, l) != l {
                    l = lookup(&rep, l)
                }
                l
            };
            let mut a = find(x);
            let mut b = find(y);
            if a < b {
                std::mem::swap(&mut a, &mut b)
            }
            if a == b {
                continue;
            }
            assert!(idx(a) > idx(b));
            rep[idx(a)] = b ^ (a & 1);
        }
        self.pairs.clear();
        for i in self.inputs + 1..self.nodes.len() {
            let mut key = self.nodes[i].map(|l| lookup(&rep, l));
            key.sort_unstable();
            let [a, b] = key;
            let current = 2 * i as u32;
            rep[i] = if rep[i] != current {
                lookup(&rep, rep[i])
            } else if a == 0 || a ^ 1 == b {
                0
            } else if a == 1 || a == b {
                b
            } else {
                *self.pairs.get(&key).unwrap_or(&current)
            };
            self.pairs.insert(key, rep[i]);
            self.nodes[i] = key;
        }
    }
}

fn read(path: &Path) -> Aig {
    Aig::read_aiger(&fs::read(path).unwrap()).unwrap()
}

fn leaves(a: &Aig) -> usize {
    a.inputs.len() + a.latchs.len()
}

fn assign(a: &Aig, d: &Dag) -> Vec<Edge> {
    assert!(leaves(a) <= d.inputs);
    let mut map = vec![0; a.num_nodes() as usize];
    for (i, m) in map.iter_mut().enumerate().take(leaves(a) + 1) {
        assert!(i == 0 || a.nodes[i as u32].is_leaf());
        *m = 2 * i as u32;
    }
    map
}

fn gate(a: &Aig, i: usize, map: &[Edge], d: &mut Dag) -> Edge {
    let n = a.nodes[i as u32];
    assert!(n.is_and());
    d.and([n.fanin0, n.fanin1].map(|l| {
        let v = encode(l);
        assert!(idx(v) < i);
        lookup(map, v)
    }))
}

fn learn(d: &mut Dag, model: Aig, proof: Aig) {
    let candidates = hints(model.clone(), leaves(&proof) as u32);
    let mut fold = vec![false; model.num_nodes() as usize];
    for h in &candidates {
        if h.cut.len() == 1 {
            fold[idx(h.original)] = true;
        }
    }
    let mut m = assign(&model, d);
    for i in leaves(&model) + 1..m.len() {
        let l = gate(&model, i, &m, d);
        m[i] = l;
        if fold[i]
            && let Some(r) = d.cancel(l)
        {
            d.merge(l, r);
            m[i] = r;
        }
    }
    let mut w = assign(&proof, d);
    let mut j = leaves(&proof) + 1;
    let mut count = 0;
    for h in candidates {
        if idx(h.witness) >= w.len() {
            continue;
        }
        while j <= idx(h.witness) {
            w[j] = gate(&proof, j, &w, d);
            j += 1;
        }
        let x = lookup(&w, h.witness);
        let y = lookup(&m, h.original);
        if x == y || idx(x) <= d.inputs {
            continue;
        }
        let cut: Vec<_> = h.cut.into_iter().map(|l| idx(lookup(&m, l))).collect();
        if d.equivalent(x, y, &cut) {
            d.merge(x, y);
            w[idx(h.witness)] = y ^ (h.witness & 1);
            count += 1;
        }
    }
    eprintln!("Verified {count} local truth table identities");
    d.rebuild();
}

// The obligation can still contain reconvergent logic after all
// successful local identifications. Encode exactly the nodes reachable
// from its remaining output. SAT and a conflict limit both leave the
// result inconclusive for the caller's independent fallback checker.
fn residual_zero(d: &Dag, root: Edge) -> bool {
    use cadical::CaDiCaL;
    use logicrs::{Var, satif::Satif};

    if root < 2 {
        return root == 0;
    }
    let mut solver = CaDiCaL::new();
    solver.new_var_to(Var::CONST);
    solver.add_clause(&[Lit::TRUE]);
    let mut map = vec![None; d.nodes.len()];
    map[0] = Some(Lit::FALSE);
    let mut pending = Vec::new();
    let mut edge = |l: Edge, sat: &mut CaDiCaL, stack: &mut Vec<usize>| {
        let i = idx(l);
        map[i]
            .get_or_insert_with(|| {
                stack.push(i);
                sat.new_var().lit()
            })
            .not_if(l & 1 != 0)
    };
    let target = edge(root, &mut solver, &mut pending);
    solver.add_clause(&[target]);
    while let Some(i) = pending.pop() {
        if i <= d.inputs {
            continue;
        }
        let out = edge(i as u32 * 2, &mut solver, &mut pending);
        let [a, b] = d.nodes[i].map(|l| {
            assert!(idx(l) < i);
            edge(l, &mut solver, &mut pending)
        });
        solver.add_clause(&[!out, a]);
        solver.add_clause(&[!out, b]);
        solver.add_clause(&[out, !a, !b]);
    }
    eprintln!("Residual variables {}", solver.num_var());
    solver.solve_limited(&[], 100_000) == Some(false)
}

fn zero(t: &Aig, d: &mut Dag) -> bool {
    assert!(t.outputs.len() == 1 && t.latchs.is_empty() && t.constraints.is_empty());
    let root = encode(t.outputs[0]);
    let mut live = vec![false; t.num_nodes() as usize];
    live[idx(root)] = true;
    for i in (d.inputs + 1..live.len()).rev() {
        if live[i] {
            let n = t.nodes[i as u32];
            for l in [n.fanin0, n.fanin1] {
                live[idx(encode(l))] = true;
            }
        }
    }
    let mut m = assign(t, d);
    for i in d.inputs + 1..m.len() {
        if live[i] {
            m[i] = gate(t, i, &m, d)
        }
    }
    residual_zero(d, lookup(&m, root))
}

fn main() {
    let args: Vec<_> = env::args_os()
        .skip(1)
        .map(std::path::PathBuf::from)
        .collect();
    assert_eq!(
        args.len(),
        3,
        "check_transition model.aig witness.aag Transition.aig"
    );
    let t = read(&args[2]);
    let mut d = Dag::new(t.inputs.len());
    learn(&mut d, read(&args[0]), read(&args[1]));
    if !zero(&t, &mut d) {
        eprintln!("Inconclusive transition reduction");
        std::process::exit(2)
    }
    println!("Verified zero transition miter");
}

#[cfg(test)]
mod tests {
    use super::*;
    fn xor(d: &mut Dag, a: Edge, b: Edge) -> Edge {
        let p = d.and([a, b]);
        let q = d.and([a ^ 1, b ^ 1]);
        d.and([p ^ 1, q ^ 1])
    }
    #[test]
    fn cancellation_preserves_polarity() {
        let mut d = Dag::new(2);
        for p in 2..=3 {
            for q in 4..=5 {
                let inner = xor(&mut d, p, q);
                for b in 0..2 {
                    for outer in 2..=3 {
                        let result = xor(&mut d, outer, inner ^ b);
                        for inv in 0..2 {
                            let edge = result ^ inv;
                            let l = d.cancel(edge).unwrap();
                            assert_eq!(idx(l), 2);
                            assert!(d.equivalent(edge, l, &[1, 2]));
                            assert!(!d.equivalent(edge, l ^ 1, &[1, 2]));
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn missing_inputs_cannot_justify_merges() {
        let mut d = Dag::new(3);
        let a = d.and([2, 4]);
        let b = d.and([4, 6]);
        let lhs = d.and([a, 6]);
        let rhs = d.and([b, 2]);
        assert!(!d.equivalent(lhs, rhs, &[1, 2]));
        assert!(d.equivalent(lhs, rhs, &[1, 2, 3]));
        assert!(!d.equivalent(lhs, b, &[1, 2, 3]));
        d.merge(rhs, lhs);
        d.rebuild();
        assert_eq!(d.and([a, 6]), d.and([b, 2]));
    }
    #[test]
    fn residual_cnf_preserves_polarity_and_shared_inputs() {
        let mut d = Dag::new(2);
        let both = d.and([2, 4]);
        let impossible = d.and([both, 3]);
        assert!(impossible > 1);
        assert!(residual_zero(&d, impossible));
        assert!(!residual_zero(&d, impossible ^ 1));
        let one = d.and([both ^ 1, 2]);
        assert!(!residual_zero(&d, one));
        assert!(!residual_zero(&d, one ^ 1));
    }

    #[test]
    fn only_accept_zero_outputs() {
        let check = |output| {
            let src = format!("aag 3 2 0 1 1\n2\n4\n{output}\n6 2 3\n");
            let t = Aig::read_aiger(src.as_bytes()).unwrap();
            zero(&t, &mut Dag::new(2))
        };
        assert!(check(6));
        assert!(!check(7));
        assert!(!check(4));
    }
}
