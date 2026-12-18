//! Recognize unsigned array multipliers by checking the weighted sum
//! column by column. All words are stored least significant bit first.
use aig::Aig;
use giputils::hash::GHashMap;
use logicrs::{Lit, Var};

pub struct Product {
    pub a: Vec<Lit>,
    pub b: Vec<Lit>,
    pub bits: Vec<Lit>,
}

impl Product {
    // Independent extrema overapproximate the domain even when operands
    // share signals. Bits above the highest difference are forced.
    pub fn bounds(&self, value: impl Fn(Lit) -> Option<bool>) -> (u128, u128) {
        let range = |word: &[Lit]| {
            word.iter().rev().fold((0u128, 0u128), |(lo, hi), &x| {
                let b = value(x);
                (
                    2 * lo + u128::from(b == Some(true)),
                    2 * hi + u128::from(b != Some(false)),
                )
            })
        };
        let (lo, hi) = range(&self.a);
        let (l, h) = range(&self.b);
        (lo * l, hi * h)
    }
}

fn pair(a: Lit, b: Lit) -> [Lit; 2] {
    [a.min(b), a.max(b)]
}

struct Network<'a> {
    aig: &'a Aig,
    ands: GHashMap<[Lit; 2], Lit>,
    // Choose the polarity of each wire that is false on the all-zero
    // assignment. This only proposes the orientation of the half adders.
    zero: Vec<bool>,
    parent: Vec<Option<Lit>>,
    merges: Vec<Vec<Lit>>,
}
impl Network<'_> {
    fn and(&self, l: Lit) -> Option<[Lit; 2]> {
        let n = self.aig.nodes[*l.var()];
        (l.polarity() && n.is_and()).then(|| pair(n.fanin0, n.fanin1))
    }
    fn gate(&self, x: Lit, y: Lit) -> Option<Lit> {
        self.ands.get(&pair(x, y)).copied()
    }
    fn oriented(&self, v: Var) -> Lit {
        v.lit().not_if(self.zero[usize::from(v)])
    }

    // Prove that l = a XOR b with both inputs in the chosen orientation.
    fn xor(&self, l: Lit) -> Option<[Lit; 2]> {
        let [p, q] = self.and(l.var().lit())?;
        let [x, y] = self.and(!p)?;
        if self.and(!q)? != pair(!x, !y) {
            return None;
        }
        let a = self.oriented(x.var());
        let b = self.oriented(y.var());
        (l.polarity() == ((x == a) == (y == b))).then_some([a, b])
    }

    // A carry from (a,b) excludes any carry produced by adding their
    // sum bit to another signal. Only then can OR replace integer addition.
    fn disjoint(&self, first: Lit, second: Lit) -> bool {
        let (Some(ab), Some(other)) = (self.and(first), self.and(second)) else {
            return false;
        };
        other
            .into_iter()
            .any(|l| self.xor(l).is_some_and(|[a, b]| pair(a, b) == ab))
    }

    fn carries(&self, mut half: Vec<Lit>) -> Option<Vec<Lit>> {
        let mut out = vec![];
        while let Some(c) = half.pop() {
            let mut carry = c;
            for &g in &self.merges[usize::from(c.var())] {
                let [x, y] = self.and(!g)?;
                let b = if !x == c {
                    !y
                } else if !y == c {
                    !x
                } else {
                    continue;
                };
                if let Some(i) = half.iter().position(|&l| l == b)
                    && (self.disjoint(c, b) || self.disjoint(b, c))
                {
                    half.swap_remove(i);
                    carry = g;
                    break;
                }
            }
            out.push(carry);
        }
        Some(out)
    }

    // For every XOR, x + y = (x XOR y) + 2*(x AND y).
    // Expand to the leaves of the parity tree, accounting for every
    // occurrence including repeated fanins.
    fn column(&self, carry: Vec<Lit>) -> Option<(Lit, Vec<Lit>, Vec<Lit>)> {
        let mut root = *carry.first()?;
        let mut depth = 0;
        while let Some(p) = self.parent[usize::from(root.var())] {
            depth += 1;
            if depth > 128 {
                return None;
            }
            root = p;
        }
        let mut stack = vec![root];
        let mut terms = vec![];
        let mut next = vec![];
        while let Some(x) = stack.pop() {
            if let Some([a, b]) = self.xor(x) {
                if next.len() >= 128 {
                    return None;
                }
                stack.extend([a, b]);
                next.push(self.gate(a, b)?);
            } else {
                terms.push(x);
            }
        }
        for c in carry {
            remove(&mut terms, c)?;
        }
        Some((root, terms, self.carries(next)?))
    }

    fn product(&self, bit1: Lit, [x, y]: [Lit; 2], [u, v]: [Lit; 2]) -> Option<Product> {
        let mut a = vec![x, u];
        let mut b = vec![v, y];
        let mut bits = vec![self.gate(x, v)?, bit1];
        let mut carry = vec![self.gate(self.gate(x, y)?, self.gate(u, v)?)?];
        // Columns zero and one are x*v and x*y + u*v. Remove all
        // already known cross products, then infer the two new bits.
        for i in 2..128 {
            let (root, mut terms, next) = self.column(carry)?;
            bits.push(root);
            for (j, &s) in a.iter().enumerate().skip(1) {
                if let Some(&t) = b.get(i - j) {
                    remove(&mut terms, self.gate(s, t)?)?;
                }
            }
            if !terms.is_empty() {
                if i != a.len() || terms.len() != 2 {
                    return None;
                }
                let mut extend = |p, q| -> Option<()> {
                    let ai = other(self.and(p)?, v)?;
                    let bi = other(self.and(q)?, x)?;
                    a.push(ai);
                    b.push(bi);
                    Some(())
                };
                extend(terms[0], terms[1]).or_else(|| extend(terms[1], terms[0]))?;
            }
            if bits.len() == 2 * a.len() {
                return next.is_empty().then_some(Product { a, b, bits });
            }
            carry = next;
        }
        None
    }
}
fn remove(xs: &mut Vec<Lit>, l: Lit) -> Option<()> {
    let i = xs.iter().position(|&x| x == l)?;
    xs.swap_remove(i);
    Some(())
}
fn other([a, b]: [Lit; 2], x: Lit) -> Option<Lit> {
    if a == x {
        Some(b)
    } else if b == x {
        Some(a)
    } else {
        None
    }
}

pub fn recognize(aig: &Aig) -> Vec<Product> {
    let size = aig.num_nodes() as usize;
    let mut net = Network {
        aig,
        ands: Default::default(),
        zero: vec![false; size],
        parent: vec![None; size],
        merges: vec![vec![]; size],
    };
    let mut seeds = vec![];
    for id in 1..aig.num_nodes() {
        let v = Var::new(id as usize);
        let Some([a, b]) = net.and(v.lit()) else {
            continue;
        };
        if a.var() >= v || b.var() >= v {
            return vec![];
        }
        net.ands.insert([a, b], v.lit());
        net.zero[id as usize] = net.oriented(a.var()) != a && net.oriented(b.var()) != b;
        let l = net.oriented(v);
        if !a.polarity() && !b.polarity() {
            for c in [a, b] {
                net.merges[usize::from(c.var())].push(!v.lit());
            }
        }
        if let Some([x, y]) = net.xor(l) {
            net.parent[usize::from(x.var())] = Some(l);
            net.parent[usize::from(y.var())] = Some(l);
            if net.and(x).is_some() && net.and(y).is_some() {
                seeds.push((l, x, y));
            }
        }
    }
    let mut out = vec![];
    'seed: for (s, p, q) in seeds {
        if net.parent[usize::from(s.var())].is_some() {
            continue;
        }
        let ([x, y], [u, v]) = (net.and(p).unwrap(), net.and(q).unwrap());
        for a in [[x, y], [y, x]] {
            for b in [[u, v], [v, u]] {
                if net.gate(a[1], b[0]).is_some()
                    && let Some(m) = net.product(s, a, b)
                {
                    out.push(m);
                    continue 'seed;
                }
            }
        }
    }
    out
}
