//! Prove pairs of gates equivalent on a common set of independent inputs.
//! Two selectors often gate the same data bus. Assigning fresh variables to
//! the selectors and bus bits cuts off the control logic. This overapproximates
//! their possible values, so a mismatch or an incomplete cut proves nothing.
use super::Lit;
type Gate = (Lit, Lit, Lit);

// A complemented edge has bit zero set. Edge 0 is false. Intern nodes
// by the whole (level, low, high) triple with a regular low edge. Cache
// collisions may evict AND results but cannot change node identities.
// The node cap leaves free space for linear probing. Reserve large
// tables only for a confirmed cut. With 13M nodes these use about
// 405 MiB including the node records, before allocator overhead.
const CAPACITY: usize = 1 << 24;
fn hash(mut k: u64) -> usize {
    k ^= k >> 32;
    k = k.wrapping_mul(0xd6e8feb86659fd93);
    k ^= k >> 32;
    (k as usize) & (CAPACITY - 1)
}
#[derive(Clone, Copy)]
struct Node {
    level: u32,
    a: u32,
    b: u32,
}

struct Bdd<'a> {
    stop: &'a dyn Fn() -> bool,
    calls: usize,
    nodes: Vec<Node>,
    unique: Vec<u32>,
    keys: Vec<u64>,
    cache: Vec<u32>,
}

impl<'a> Bdd<'a> {
    fn new(stop: &'a dyn Fn() -> bool) -> Self {
        Self {
            stop,
            calls: 0,
            nodes: vec![Node {
                level: 999,
                a: 0,
                b: 0,
            }],
            unique: vec![0; CAPACITY],
            keys: vec![0; CAPACITY],
            cache: vec![0; CAPACITY],
        }
    }
    fn mk(&mut self, l: u32, a: u32, b: u32) -> Option<u32> {
        if a == b {
            return Some(a);
        }
        let c = a & 1;
        let a = a ^ c;
        let b = b ^ c;
        let key = ((l as u64) << 54) | ((a as u64) << 27) | (b as u64);
        let mut i = hash(key);
        while self.unique[i] != 0 {
            let n = self.unique[i];
            let d = self.nodes[n as usize];
            if d.level == l && d.a == a && d.b == b {
                return Some(2 * n + c);
            }
            i = (i + 1) & (CAPACITY - 1)
        }
        let n = self.nodes.len() as u32;
        if n > 13_000_000 {
            return None;
        }
        self.unique[i] = n;
        self.nodes.push(Node { level: l, a, b });
        Some(n * 2 + c)
    }
    fn and(&mut self, x: u32, y: u32) -> Option<u32> {
        self.calls += 1;
        if self.calls > 160_000_000 || (self.calls % 65_536 == 0 && (self.stop)()) {
            return None;
        }
        let (x, y) = (x.min(y), x.max(y));
        if x == 0 || x == (y ^ 1) {
            return Some(0);
        }
        if x == 1 || x == y {
            return Some(y);
        }
        let k = ((x as u64) << 32) | (y as u64);
        let i = hash(k);
        if self.keys[i] == k {
            return Some(self.cache[i]);
        }
        let a = self.nodes[(x >> 1) as usize];
        let b = self.nodes[(y >> 1) as usize];
        let l = a.level.min(b.level);
        let lo = self.and(
            if l == a.level { a.a ^ (x & 1) } else { x },
            if l == b.level { b.a ^ (y & 1) } else { y },
        )?;
        let hi = self.and(
            if l == a.level { a.b ^ (x & 1) } else { x },
            if l == b.level { b.b ^ (y & 1) } else { y },
        )?;
        let r = self.mk(l, lo, hi)?;
        self.keys[i] = k;
        self.cache[i] = r;
        Some(r)
    }
}

fn index(l: Lit) -> usize {
    usize::from(l.var())
}
// Select the pair with the most shared operands. Check both cones
// bottom up before allocating a decision diagram.
fn detect(gates: &[Gate], x: Lit, y: Lit) -> Option<Vec<usize>> {
    // The caller adds gates topologically and x is the newest variable.
    let n = index(x) + 1;
    debug_assert_eq!(gates.last().map(|g| g.0), Some(x));
    if n < 2 || index(y) >= n {
        return None;
    }
    let mut live = vec![false; n];
    live[index(x)] = true;
    live[index(y)] = true;
    let mut count = 0;
    let mut fanout = vec![0; n];
    for &(v, a, b) in gates.iter().rev() {
        if live[index(v)] {
            count += 1;
            for w in [index(a), index(b)] {
                live[w] = true;
                fanout[w] += 1;
            }
        }
    }
    if count < 500 {
        return None;
    }
    use std::collections::{BTreeMap, BTreeSet};
    let mut partners = BTreeMap::<usize, BTreeSet<usize>>::new();
    for &(v, a, b) in gates {
        if !live[index(v)] {
            continue;
        }
        for (u, w) in [(index(a), index(b)), (index(b), index(a))] {
            if fanout[u] >= 16 {
                partners.entry(u).or_default().insert(w);
            }
        }
    }
    if partners.len() > 256 {
        return None;
    }
    let mut best = vec![];
    for (&u, s) in &partners {
        for (&v, t) in partners.range(u + 1..) {
            if s.len().min(t.len()) < 16 {
                continue;
            }
            let mut c = vec![u, v];
            c.extend(s.intersection(t));
            if c.len() > best.len() {
                best = c;
            }
        }
    }
    if best.len() < 18 || best.len() > 38 {
        return None;
    }
    let mut known = vec![false; n];
    known[0] = true;
    for &v in &best {
        known[v] = true;
    }
    for &(v, a, b) in gates {
        known[index(v)] |= known[index(a)] && known[index(b)];
    }
    if known[index(x)] && known[index(y)] {
        Some(best)
    } else {
        None
    }
}

struct Domain<'a> {
    bdd: Bdd<'a>,
    values: Vec<Option<u32>>,
}

impl Domain<'_> {
    fn eval(&mut self, gates: &[Gate], k: Lit, depth: usize) -> Option<u32> {
        let j = index(k);
        let sign = u32::from(!k.polarity());
        if depth > 1024 {
            return None;
        }
        if j >= self.values.len() {
            self.values.resize(j + 1, None);
        }
        if let Some(d) = self.values[j] {
            return Some(d ^ sign);
        }
        let &(_, u, v) = gates
            .binary_search_by_key(&j, |&(l, _, _)| index(l))
            .ok()
            .map(|i| &gates[i])?;
        let a = self.eval(gates, u, depth + 1)?;
        let b = self.eval(gates, v, depth + 1)?;
        let r = self.bdd.and(a, b)?;
        self.values[j] = Some(r);
        Some(r ^ sign)
    }
}

#[derive(Default)]
pub(super) struct Sweep<'a> {
    domain: Option<Domain<'a>>,
    attempts: usize,
}

impl<'a> Sweep<'a> {
    pub(super) fn equivalent(
        &mut self,
        gates: &[Gate],
        x: Lit,
        y: Lit,
        stop: &'a dyn Fn() -> bool,
    ) -> bool {
        if self.domain.is_none() {
            if self.attempts >= 512 || stop() {
                return false;
            }
            self.attempts += 1;
            let Some(cut) = detect(gates, x, y) else {
                return false;
            };
            let mut bdd = Bdd::new(stop);
            let mut values = vec![None; index(x) + 1];
            values[0] = Some(0);
            for (level, v) in cut.into_iter().enumerate() {
                if v == 0 || values[v].is_some() {
                    return false;
                }
                values[v] = bdd.mk(level as u32, 0, 1);
            }
            self.domain = Some(Domain { bdd, values });
        }
        let d = self.domain.as_mut().unwrap();
        if let Some(l) = d.eval(gates, x, 0)
            && let Some(r) = d.eval(gates, y, 0)
        {
            l == r
        } else {
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::Var;

    #[test]
    fn complemented_edges_match_all_three_input_functions() {
        let mut bdd = Bdd::new(&|| false);
        let mut functions = vec![0];
        for i in 0..8 {
            let mut minterm = 1;
            for level in 0..3 {
                let bit = bdd.mk(level, 0, 1).unwrap();
                minterm = bdd.and(minterm, bit ^ (1 - ((i >> level) & 1))).unwrap();
            }
            for j in 0..functions.len() {
                let sum = bdd.and(minterm ^ 1, functions[j] ^ 1).unwrap() ^ 1;
                functions.push(sum);
            }
        }
        let mut distinct = functions.clone();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), 256);
        for (i, &x) in functions.iter().enumerate() {
            assert_eq!(x ^ 1, functions[255 - i]);
            for (j, &y) in functions.iter().enumerate() {
                assert_eq!(bdd.and(x, y), Some(functions[i & j]));
            }
        }
    }

    #[test]
    fn compare_bus_products_and_reject_missing_inputs() {
        let lit = |i| Var::new(i).lit();
        let mut gates = vec![];
        let mut product = |a, b| {
            let v = lit(24 + gates.len());
            gates.push((v, a, b));
            v
        };
        let mut left = lit(1);
        let mut right = lit(2);
        for i in 0..256 {
            let x = product(lit(1), lit(3 + i % 16));
            let y = product(lit(2), lit(18 - i % 16));
            left = product(left, x);
            right = product(right, y);
        }
        let y = product(lit(2), left);
        let x = product(lit(1), right);
        let mut sweep = Sweep::default();
        assert!(sweep.equivalent(&gates, x, y, &|| false));
        assert!(!sweep.equivalent(&gates, x, !y, &|| false));
        let extra = lit(24 + gates.len());
        gates.push((extra, x, lit(19)));
        assert!(!sweep.equivalent(&gates, extra, y, &|| false));
        assert!(detect(&gates, extra, y).is_none());
    }
}
