//! Exhaustively split a combinational Certifaiger obligation. A satisfying
//! assignment must obey all equivalences in the top conjunction. Replace
//! their input sides simultaneously and check every cofactor for UNSAT.
use aig::Aig;
use logicrs::{Lit, Var, satif::Satif};
use std::{
    collections::{HashMap, HashSet},
    env, fs,
};

fn index(l: u32) -> usize {
    (l / 2) as usize
}
fn encode(l: Lit) -> u32 {
    *l.var() * 2 + u32::from(!l.polarity())
}
fn get(map: &[u32], l: u32) -> u32 {
    map[index(l)] ^ (l & 1)
}
fn lit(l: u32) -> Lit {
    Var::new(index(l)).lit().not_if(l & 1 != 0)
}

#[path = "check_induction/interleaved.rs"]
mod interleaved;

struct Miter {
    n: usize,
    gates: Vec<[u32; 2]>,
    root: u32,
}
impl Miter {
    fn read(a: Aig) -> Self {
        assert!(a.outputs.len() == 1 && a.latchs.is_empty() && a.constraints.is_empty());
        let n = a.inputs.len();
        let mut gates = vec![[0, 0]; a.num_nodes() as usize];
        for (i, pair) in gates.iter_mut().enumerate().skip(1) {
            let node = a.nodes[i as u32];
            if i <= n {
                assert!(node.is_leaf());
                continue;
            }
            assert!(node.is_and());
            *pair = [encode(node.fanin0), encode(node.fanin1)];
            assert!(pair.iter().all(|&x| index(x) < i));
        }
        Self {
            n,
            gates,
            root: encode(a.outputs[0]),
        }
    }
    fn forced(&self) -> HashMap<usize, u32> {
        let mut seen = HashSet::new();
        let mut clauses = std::collections::BTreeSet::new();
        let mut stack = vec![self.root];
        while let Some(x) = stack.pop() {
            if index(x) <= self.n || !seen.insert(x) {
                continue;
            }
            let [a, b] = self.gates[index(x)];
            if x & 1 == 0 {
                stack.extend([a, b]);
            } else {
                clauses.insert([a, b]);
            }
        }
        let mut eq = HashMap::new();
        // !(a && b) and !(!a && !b) imply a == !b.
        for &[a, b] in &clauses {
            if !clauses.contains(&[a ^ 1, b ^ 1]) {
                continue;
            }
            // For two inputs prefer the later variable, which is
            // normally the successor in a two-frame obligation.
            let (x, y) = if index(a) <= self.n && (index(b) > self.n || index(a) > index(b)) {
                (a, b)
            } else {
                (b, a)
            };
            if (1..=self.n).contains(&index(x)) {
                eq.insert(index(x), y ^ 1 ^ (x & 1));
            }
        }
        eq
    }
    fn cone(&self, roots: impl Iterator<Item = u32>) -> Vec<usize> {
        let mut live = vec![false; self.gates.len()];
        for root in roots {
            live[index(root)] = true;
        }
        let mut out = vec![];
        for i in (self.n + 1..live.len()).rev() {
            if live[i] {
                out.push(i);
                for x in self.gates[i] {
                    live[index(x)] = true;
                }
            }
        }
        out.reverse();
        out
    }
}

// Pick the most widely shared internal gate in the next-state logic.
// Neither its meaning nor its polarity needs to be known.
fn check(m: &Miter) -> bool {
    let eq = m.forced();
    let rhs = m.cone(eq.values().copied());
    let cone = m.cone(std::iter::once(m.root));
    let mut freq = vec![0; m.gates.len()];
    for &i in &rhs {
        for a in m.gates[i] {
            freq[index(a)] += 1;
        }
    }
    let Some(&split) = rhs.iter().max_by_key(|&&i| freq[i]) else {
        return false;
    };
    println!("Found {} forced inputs, splitting gate {split}", eq.len());
    for value in 0..=1 {
        let mut s = cadical::CaDiCaL::new();
        s.new_var_to(Var::new(m.n));
        s.add_clause(&[Lit::TRUE]);
        let mut gates = HashMap::new();

        let mut map = vec![0; m.gates.len()];
        for (i, x) in map.iter_mut().take(m.n + 1).enumerate() {
            *x = (i as u32) * 2;
        }
        // First evaluate the right sides with the original inputs. Any model
        // of the miter in this case agrees with the substitutions, even if
        // a right side itself depends on an input being replaced.
        for (pass, order) in [&rhs, &cone].into_iter().enumerate() {
            for &i in order {
                if pass == 1 && i == split {
                    continue;
                }
                let mut args = m.gates[i].map(|x| get(&map, x));
                args.sort_unstable();
                let [a, b] = args;
                map[i] = if a == 0 || a ^ 1 == b {
                    0
                } else if a == 1 || a == b {
                    b
                } else {
                    *gates.entry(args).or_insert_with(|| {
                        let l = s.new_var().lit();
                        s.add_clause(&[!l, lit(a)]);
                        s.add_clause(&[!l, lit(b)]);
                        s.add_clause(&[l, !lit(a), !lit(b)]);
                        encode(l)
                    })
                };
                if i == split {
                    s.add_clause(&[lit(map[i] ^ value ^ 1)]);
                    map[i] = value;
                }
            }
            if pass == 0 {
                let changes: Vec<_> = eq.iter().map(|(&k, &x)| (k, get(&map, x))).collect();
                for (k, x) in changes {
                    map[k] = x;
                }
            }
        }
        let out = get(&map, m.root);
        if out != 0 && s.solve_limited(&[lit(out)], 900_000) != Some(false) {
            return false;
        }
        println!("Verified induction case {value}");
    }
    true
}

fn main() {
    let path = env::args_os()
        .nth(1)
        .expect("check_induction Inductive.aig");
    let m = Miter::read(Aig::read_aiger(&fs::read(path).unwrap()).unwrap());
    if m.gates.len() > 500_000 && interleaved::check(&m).is_some() {
        return;
    }
    if !check(&m) {
        std::process::exit(2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaust_both_split_values_and_literal_polarities() {
        // x3 == (x1 && x2), with an extra condition on x3 and a final
        // two-literal conjunction. Cross-check against all eight inputs.
        for a in 2..=9 {
            for b in 2..=9 {
                for flag in 6..=7 {
                    let m = Miter {
                        n: 3,
                        gates: vec![
                            [0, 0],
                            [0, 0],
                            [0, 0],
                            [0, 0],
                            [2, 4],
                            [8, 7],
                            [9, 6],
                            [11, 13],
                            [14, flag],
                            [a, b],
                            [16, 18],
                        ],
                        root: 20,
                    };
                    let sat = (0..8).any(|bits| {
                        let mut map = vec![0, bits & 1, (bits >> 1) & 1, bits >> 2];
                        for &[x, y] in &m.gates[4..] {
                            map.push(get(&map, x) & get(&map, y));
                        }
                        get(&map, m.root) == 1
                    });
                    assert_eq!(check(&m), !sat);
                }
            }
        }
    }
}
