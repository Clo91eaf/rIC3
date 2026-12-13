//! Find candidate stages and register reads for a delayed comparison.
//! The recognizer only proposes lemmas. The induction engine checks each
//! one against the complete transition relation.
use super::{Transys, TransysIf, product::Circuit};
use logicrs::{Lit, Var};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn candidate(
    latches: usize,
    inputs: usize,
    nodes: usize,
    constraints: usize,
    bads: usize,
) -> bool {
    (1024..=16384).contains(&latches)
        && inputs >= 256
        && inputs <= 8192
        && nodes <= 150_000
        && (1..=8).contains(&constraints)
        && bads == 1
}

pub(crate) struct Pipeline {
    pub stages: [Lit; 3],
    pub seen: Lit,
    pub guard: Vec<Lit>,
    pub errors: Vec<Lit>,
    pub reads: Vec<(Lit, Lit)>,
    pub clean: Vec<Lit>,
}

fn parts(c: &Circuit, x: Lit) -> Option<Vec<Lit>> {
    let mut todo = vec![x];
    let mut leaves = vec![];
    while let Some(l) = todo.pop() {
        if let Some((a, b)) = c.gate(l) {
            todo.extend([a, b])
        } else {
            leaves.push(l)
        }
        if leaves.len() + todo.len() > 128 {
            return None;
        }
    }
    Some(leaves)
}

impl Pipeline {
    pub fn read(ts: &Transys) -> Option<Self> {
        if !candidate(
            ts.latch.len(),
            ts.input.len(),
            ts.rel.num_var(),
            ts.constraint.len(),
            ts.bad.len(),
        ) {
            return None;
        }
        let c = Circuit::read(ts)?;
        let errors: Vec<_> = parts(&c, !ts.bad[0])?.into_iter().map(|x| !x).collect();
        if errors.len() < 2 {
            return None;
        }
        let mut guard = parts(&c, errors[0])?;
        guard.retain(|l| ts.is_latch(l.var()));
        for &e in &errors[1..] {
            let leaves = parts(&c, e)?;
            guard.retain(|l| leaves.contains(l));
        }
        if guard.len() < 2 {
            return None;
        }
        // A rising edge is represented by the signal and an inverted copy
        // of its preceding value. Find a common reset and the two data stages.
        let (done, reset) = guard.iter().filter(|x| !x.polarity()).find_map(|&x| {
            let (a, b) = c.gate(ts.next(!x))?;
            [(a, b), (b, a)]
                .into_iter()
                .find(|(d, r)| d.polarity() && guard.contains(d) && ts.input.contains(&r.var()))
        })?;
        let drivers = |l: Lit| -> Option<Vec<Lit>> {
            let mut result = vec![];
            for y in parts(&c, ts.next(l))? {
                if y == reset {
                    continue;
                }
                for z in parts(&c, !y)? {
                    let (a, b) = c.gate(!z).unwrap_or((!z, Lit::FALSE));
                    result.extend(
                        [a, b]
                            .into_iter()
                            .filter(|x| *x != l && x.polarity() && ts.is_latch(x.var())),
                    );
                }
            }
            Some(result)
        };
        let [second] = drivers(done)?[..] else {
            return None;
        };
        let [first] = drivers(second)?[..] else {
            return None;
        };
        let (seen, issue) = guard.iter().filter(|x| x.polarity()).find_map(|&x| {
            drivers(x)?.into_iter().find_map(|y| {
                let q = parts(&c, ts.next(y))?;
                (q.contains(&!x) && q.contains(&!y)).then_some((x, y))
            })
        })?;
        let clean = before_issue(ts, &c, issue, reset);
        Some(Self {
            stages: [issue, first, second],
            seen,
            guard,
            errors,
            clean,
            reads: reads(ts, &c)?,
        })
    }
}

fn id(l: Lit) -> usize {
    usize::from(l.var())
}

// Guess which reset bits remain zero until the first issue. Ternary
// evaluation forgets any bit whose next value is no longer certain.
fn before_issue(ts: &Transys, c: &Circuit, issue: Lit, reset: Lit) -> Vec<Lit> {
    let mut clean = ts
        .latch()
        .filter(|v| ts.init(*v) == Some(Lit::FALSE))
        .map(|v| v.lit())
        .collect::<Vec<_>>();
    let mut values = vec![None; c.gates.len()];
    let value = |values: &[Option<bool>], l: Lit| values[id(l)].map(|v| v == l.polarity());
    for _ in 0..128 {
        values.fill(None);
        values[0] = Some(false);
        for &x in &clean {
            values[id(x)] = Some(false);
        }
        values[id(issue)] = Some(false);
        values[id(reset)] = Some(reset.polarity());
        for (j, g) in c.gates.iter().enumerate() {
            if let Some((a, b)) = *g {
                values[j] = match (value(&values, a), value(&values, b)) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                };
            }
        }
        let n = clean.len();
        clean.retain(|&l| value(&values, ts.next(l)) == Some(false));
        if clean.len() == n {
            return clean;
        }
    }
    vec![]
}

// Recover two reference reads with five address bits and 31 independently
// stored registers, and two implementation words with shared selectors.
// Pair implementation words only if their bits meet in 32 distinct gates.
fn reads(ts: &Transys, c: &Circuit) -> Option<Vec<(Lit, Lit)>> {
    const WIDTH: usize = 32;
    let n = c.gates.len();
    let ni = ts.input.len().div_ceil(64);
    let stride = ni + ts.latch.len().div_ceil(64);
    let mut cones = vec![0u64; n.checked_mul(stride).filter(|s| *s <= 32_000_000)?];
    let mut uses = vec![0usize; n];
    for (base, leaves) in [(0, &ts.input), (ni, &ts.latch)] {
        for (i, v) in leaves.iter().enumerate() {
            cones[usize::from(*v) * stride + base + i / 64] |= 1 << (i % 64);
        }
    }
    for (j, g) in c.gates.iter().enumerate() {
        if let Some((a, b)) = *g {
            let (x, y) = (id(a), id(b));
            uses[x] += 1;
            uses[y] += 1;
            for h in 0..stride {
                cones[j * stride + h] = cones[x * stride + h] | cones[y * stride + h];
            }
        }
    }
    let inputs = |v: usize| &cones[v * stride..v * stride + ni];
    let latches = |v: usize| &cones[v * stride + ni..(v + 1) * stride];
    let count = |s: &[u64]| s.iter().map(|w| w.count_ones()).sum::<u32>();
    let mut small = BTreeMap::<_, Vec<usize>>::new();
    let mut large = BTreeMap::<_, Vec<usize>>::new();
    for (j, g) in c.gates.iter().enumerate() {
        let Some((a, b)) = *g else { continue };
        let m = count(latches(j));
        if m == 31 && uses[j] >= 2 && count(inputs(j)) == 5 {
            small.entry(inputs(j)).or_default().push(j);
        } else if m >= 128 {
            for sel in [a, b] {
                if uses[id(sel)] >= WIDTH {
                    large.entry((sel, count(inputs(j)))).or_default().push(j);
                }
            }
        }
    }
    let words = |groups: Vec<Vec<usize>>| {
        groups
            .into_iter()
            .filter(|v| v.len() == WIDTH)
            .map(|mut v| {
                v.sort_by_key(|&j| {
                    latches(j)
                        .iter()
                        .enumerate()
                        .find_map(|(k, &b)| (b != 0).then(|| k * 64 + b.trailing_zeros() as usize))
                });
                v
            })
            .collect::<Vec<_>>()
    };
    let mut reference = words(small.into_values().collect());
    if reference.len() != 2 {
        return None;
    }
    let rtl = words(large.into_values().collect());
    let mut owners = vec![vec![]; n];
    for (k, v) in rtl.iter().enumerate() {
        for &j in v {
            owners[j].push(k);
        }
    }
    let mut links = BTreeMap::<_, BTreeSet<_>>::new();
    for &(a, b) in c.gates.iter().flatten() {
        let (x, y) = (id(a), id(b));
        for &u in &owners[x] {
            for &v in &owners[y] {
                if u != v {
                    links
                        .entry((u.min(v), u.max(v)))
                        .or_default()
                        .insert((x.min(y), x.max(y)));
                }
            }
        }
    }
    let ((a, b), _) = links
        .into_iter()
        .filter(|&((a, b), ref pairs)| {
            pairs.len() == WIDTH
                && count(latches(rtl[a][0])) == count(latches(rtl[b][0]))
                && rtl[a]
                    .iter()
                    .chain(&rtl[b])
                    .filter(|&&v| uses[v] > 2)
                    .count()
                    >= WIDTH
        })
        .min_by_key(|&((a, _), _)| count(latches(rtl[a][0])))?;
    let mut implementation = [&rtl[a], &rtl[b]];
    reference.sort_by(|a, b| inputs(a[0]).iter().rev().cmp(inputs(b[0]).iter().rev()));
    implementation.sort_by(|a, b| inputs(a[0]).iter().rev().cmp(inputs(b[0]).iter().rev()));
    Some(
        implementation
            .into_iter()
            .flatten()
            .zip(reference.iter().flatten())
            .map(|(&x, &y)| (Var::new(x).lit(), !Var::new(y).lit()))
            .collect(),
    )
}
