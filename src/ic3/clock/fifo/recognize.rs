use super::{Circuit, Decoder, Set, Wire, get, index, only};
impl Circuit {
    fn evaluate(&self, assign: &mut [u64], nodes: &[usize]) {
        let value = |m: &[u64], e: Wire| {
            if e & 1 == 0 {
                m[index(e)]
            } else {
                !m[index(e)]
            }
        };
        for &v in nodes {
            let [a, b] = self.gates[v];
            assign[v] = value(assign, a) & value(assign, b);
        }
    }
    pub(super) fn cone(&self, roots: impl IntoIterator<Item = Wire>) -> Vec<usize> {
        let mut mark = vec![false; self.gates.len()];
        let mut stack: Vec<_> = roots.into_iter().map(index).collect();
        while let Some(v) = stack.pop() {
            if v > self.leaves && !mark[v] {
                mark[v] = true;
                stack.extend(self.gates[v].map(index));
            }
        }
        (self.leaves + 1..mark.len()).filter(|&v| mark[v]).collect()
    }
    fn table(&self, out: Wire, x: &[usize]) -> Vec<bool> {
        let nodes = self.cone([out]);
        let mut m = vec![0u64; self.gates.len()];
        let mut r = vec![];
        for start in (0..1usize << x.len()).step_by(64) {
            for (j, &v) in x.iter().enumerate() {
                m[v] = (0..64).fold(0, |acc, b| acc | ((((start + b) >> j) & 1) as u64) << b);
            }
            self.evaluate(&mut m, &nodes);
            for b in 0..64 {
                r.push((m[index(out)] >> b & 1 != 0) ^ (out & 1 == 1));
            }
        }
        r
    }
}
fn array<const N: usize>(s: impl IntoIterator<Item = usize>) -> Option<[usize; N]> {
    s.into_iter().collect::<Vec<_>>().try_into().ok()
}
// Recognize a request AND a 4:1 multiplexer. The three real addresses
// select valid latches, while the fourth uses an unconstrained input.
// Resolve address bit significance from the pointer increment later.
fn select(d: &Circuit, n: usize, bad: Wire) -> Option<([usize; 2], [usize; 3], usize)> {
    let s = d.support(bad);
    if s.len() != 7 || s.iter().filter(|&&v| v <= n).count() != 5 {
        return None;
    }
    let leaves: Vec<_> = s.into_iter().collect();
    let t = d.table(bad, &leaves);
    let decreasing = |j: usize| (0..128).any(|k| k >> j & 1 == 0 && t[k] && !t[k | (1 << j)]);
    let [a, b] = array((0..5).filter(|&j| decreasing(j)))?;
    for g in 5..=6 {
        let mut slots = [0; 4];
        let mut found = true;
        for m in 0..4 {
            let pos = only((0..7).filter(|&j| {
                j != a
                    && j != b
                    && j != g
                    && (0..128usize).all(|k| {
                        k >> a & 1 != m & 1
                            || k >> b & 1 != m >> 1
                            || t[k] == (k >> g & 1 != 0 && k >> j & 1 != 0)
                    })
            }));
            if let Some(j) = pos {
                slots[m] = leaves[j];
            } else {
                found = false;
                break;
            }
        }
        if found && slots[3] > n && slots[..3].iter().all(|&v| v <= n) {
            return Some((
                [leaves[a], leaves[b]],
                array(slots[..3].iter().copied())?,
                leaves[g],
            ));
        }
    }
    None
}
impl Circuit {
    fn specialize(&mut self, roots: &[Wire], clear: &[usize], set: &[usize]) -> Vec<Wire> {
        let mut m: Vec<_> = (0..self.gates.len()).map(Circuit::leaf).collect();
        for &v in clear {
            m[v] = 0
        }
        for &v in set {
            m[v] = 1
        }
        for k in self.cone(roots.iter().copied()) {
            let [a, b] = self.gates[k].map(|x| get(&m, x));
            m[k] = self.and(a, b);
        }
        roots.iter().map(|&e| get(&m, e)).collect()
    }
    fn first_bit(&mut self, next: &[Wire], ptr: &[usize; 2]) -> Option<usize> {
        let [a, b] = ptr.map(|j| next[j]);
        let v = self.specialize(&[a, b], ptr, &[]);
        match (v[0], v[1]) {
            (0, z) if z > 1 => Some(1),
            (z, 0) if z > 1 => Some(0),
            _ => None,
        }
    }
}
pub(super) fn recognize(
    d: &mut Circuit,
    next: &[Wire],
    bad: Wire,
    enable: Wire,
    cons: &[Wire],
) -> Option<Decoder> {
    let n = next.len() - 1;
    let (mut wr, mut valid, request) = select(d, n, bad)?;
    let merged = |xs: &[usize]| d.distances(xs.iter().map(|&j| next[j]));
    let support = |xs: &[usize]| merged(xs).into_iter().map(|(v, _)| v).collect::<Set>();
    let request_count = only(
        cons.iter()
            .map(|&c| d.support(c))
            .filter(|s| s.contains(&request) && s.iter().any(|&v| v <= n)),
    )?
    .into_iter()
    .filter(|&v| v <= n)
    .collect::<Vec<_>>();
    if request_count.len() > 8 {
        return None;
    }
    // Separate shared pipeline logic from write address and request counters.
    let write_deps = support(&wr);
    let request_deps = support(&request_count);
    let valid_deps = support(&valid);
    if valid_deps.len() > 2048 || (&request_deps - &write_deps).len() > 64 {
        return None;
    }
    let mut control = Set::from(wr);
    control.extend(valid);
    control.extend(request_count.iter().copied());
    control.extend(
        d.distances([enable])
            .into_iter()
            .map(|p| p.0)
            .filter(|&j| j <= n)
            .take(2),
    );
    let delta = (&write_deps ^ &request_deps)
        .into_iter()
        .filter(|&j| j <= n)
        .collect::<Set>();
    control.extend(delta);
    let common = (&write_deps & &request_deps)
        .into_iter()
        .filter(|&v| v <= n && !control.contains(&v))
        .collect::<Set>();
    control.extend(
        merged(&wr)
            .into_iter()
            .map(|p| p.0)
            .filter(|j| common.contains(j))
            .take(2),
    );
    // The nearest controls outside the write cone are candidates for
    // the read pointer, current offset and an exceptional read.
    let readers: Vec<_> = merged(&valid)
        .into_iter()
        .map(|p| p.0)
        .filter(|&v| v <= n && !write_deps.contains(&v) && !valid.contains(&v))
        .take(4)
        .collect();
    let [mut lo, mut hi, offset, flag, ..] = readers[..] else {
        return None;
    };
    control.extend([lo, hi, offset, flag]);
    // Partition by dependencies outside the two cones. The count adder
    // references the four low bits of the two incoming halfwords.
    let mut wide = vec![];
    let mut pause = vec![];
    let mut sum = vec![];
    let context = &write_deps | &request_deps;
    for v in (&request_deps - &write_deps)
        .into_iter()
        .filter(|&j| j <= n && !request_count.contains(&j))
    {
        let deps = d.support(next[v]);
        let extra = &deps - &context;
        let pins: Set = extra.iter().copied().filter(|&x| x > n).collect();
        if extra.len() > 16 {
            wide.push(v)
        } else if pins.len() == 4 {
            sum.push((v, pins, deps));
        } else if !extra.is_empty() {
            let linked: Vec<_> = extra
                .into_iter()
                .filter(|&x| x <= n && d.support(next[x]).len() <= request_deps.len() + 8)
                .collect();
            if !linked.is_empty() {
                control.extend(linked);
                pause.push(v)
            }
        }
    }
    let output = only(wide.into_iter())?;
    let paused = only(pause.into_iter())?;
    // Higher bits in the carry chain depend on all the lower ones.
    sum.sort_by_key(|v| v.2.len());
    let count = array::<3>(sum.iter().map(|v| v.0))?;
    let pins = &sum[0].1;
    let extra = &sum[0].2 - &context;
    let both = array::<2>(extra.into_iter().filter(|&x| x <= n))?;
    control.extend(both);
    let [a, b] = both;
    let aligned = match (
        d.support(next[a]).contains(&b),
        d.support(next[b]).contains(&a),
    ) {
        (true, false) => b,
        (false, true) => a,
        _ => return None,
    };
    let control = control.into_iter().collect::<Vec<_>>();
    // Match the four input bits to individual storage bits by testing
    // which write address enables each input dependency.
    let mut storage = vec![];
    for v in (&valid_deps - &write_deps)
        .into_iter()
        .filter(|&v| v <= n && !control.contains(&v))
    {
        let s = d.support(next[v]);
        let common = &s & pins;
        if common.len() == 1 && s.contains(&v) {
            storage.push((v, *common.first()?))
        }
    }
    if storage.len() != 12 {
        return None;
    }
    let u = d.specialize(&[next[aligned]], &[aligned], &[])[0];
    let upper = &d.support(u) & pins;
    if upper.len() != 2 {
        return None;
    }
    if d.first_bit(next, &wr)? == 1 {
        wr.swap(0, 1);
        valid.swap(1, 2);
    }
    if d.first_bit(next, &[lo, hi])? == 1 {
        std::mem::swap(&mut lo, &mut hi);
    }
    let mut data = [[[0; 2]; 2]; 3];
    for (j, row) in data.iter_mut().enumerate() {
        let ones = wr
            .iter()
            .enumerate()
            .filter(|&(i, _)| j >> i & 1 == 1)
            .map(|(_, v)| *v)
            .collect::<Vec<_>>();
        let roots = storage.iter().map(|&(v, _)| next[v]).collect::<Vec<_>>();
        let moved = d.specialize(&roots, &wr, &ones);
        for k in 0..2 {
            row[k] = array(storage.iter().zip(&moved).filter_map(|(&(v, p), &x)| {
                (upper.contains(&p) == (k == 1) && d.support(x).contains(&p)).then_some(v)
            }))?;
        }
    }
    Some(Decoder {
        control,
        rd: [lo, hi],
        valid,
        data,
        offset,
        aligned,
        count,
        output,
        paused,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinguish_address_valid_and_enable_without_pin_order() {
        let mut d = Circuit::new(7);
        for [a, b, x, y, z, e, u] in [[1, 2, 3, 4, 5, 6, 7], [4, 2, 5, 3, 1, 7, 6]] {
            let mut mux = 0;
            for (addr, bit) in [x, y, z, u].into_iter().enumerate() {
                let l = Circuit::leaf(a) ^ ((addr & 1) as u32 ^ 1);
                let h = Circuit::leaf(b) ^ ((addr >> 1) as u32 ^ 1);
                let hit = d.and(l, h);
                let arm = d.and(hit, Circuit::leaf(bit));
                mux = d.or(mux, arm);
            }
            let bad = d.and(mux, Circuit::leaf(e));
            let result = if a < b {
                ([a, b], [x, y, z], e)
            } else {
                ([b, a], [x, z, y], e)
            };
            assert_eq!(select(&d, 5, bad), Some(result));
            assert_eq!(select(&d, 4, bad), None);
            assert_eq!(select(&d, 6, bad), None);
            assert_eq!(select(&d, 5, bad ^ 1), None);
        }
    }

    #[test]
    fn reached_set_is_exact_with_duplicate_and_unsorted_states() {
        let mut d = Circuit::new(7);
        let mut states = [54, 0, 21, 3, 19, 54, 127];
        let vars = [7, 4, 3, 2, 5, 6, 1];
        let root = d.diagram(&vars, &mut states, 0);
        for (j, &accepted) in d.table(root, &vars).iter().enumerate() {
            assert_eq!(accepted, states.contains(&(j as u64)));
        }
    }
}
