//! Guess conserved sums and conditional equalities in word-oriented loops.
//! A failed induction step identifies a control location and a state to
//! exclude. Sample changes at that location to filter the templates.
use super::greater;
use crate::transys::{Transys, TransysIf, unroll::TransysUnroll};
use logicrs::{Lit, satif::Satif};

fn eq(ts: &mut Transys, a: &[Lit], b: &[Lit]) -> Lit {
    let v: Vec<_> = a
        .iter()
        .zip(b)
        .map(|(&x, &y)| !ts.rel.new_xor(x, y))
        .collect();
    ts.rel.new_and(v)
}

fn add(ts: &mut Transys, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
    let mut carry = Lit::FALSE;
    let mut r = vec![];
    for (&x, &y) in a.iter().zip(b).rev() {
        let xy = ts.rel.new_xor(x, y);
        r.push(ts.rel.new_xor(xy, carry));
        let p = ts.rel.new_and([x, y]);
        let q = ts.rel.new_and([xy, carry]);
        carry = ts.rel.new_or([p, q]);
    }
    r.reverse();
    r
}

// Recognize a validity bit, a reset latch, control bits and 32-bit
// registers whose next values come from inputs. A layout mismatch can
// only produce bad proposals, which have to pass full SAT checks.
pub(super) fn propose(ts: &mut Transys, stop: impl Fn() -> bool) -> Option<Vec<Lit>> {
    let la: Vec<_> = ts.latch().map(|v| v.lit()).collect();
    let n = (la.len() - 2) % 32 + 2;
    let w: Vec<_> = la[n..].chunks_exact(32).collect();
    if !(4..=9).contains(&w.len())
        || !(3..=10).contains(&n)
        || ts.init(la[0].var()) != Some(Lit::FALSE)
        || ts.init(la[1].var()) != Some(Lit::FALSE)
        || ts.next(la[1]) != Lit::TRUE
        || la[2..]
            .iter()
            .any(|&l| !ts.input.contains(&ts.next(l).var()))
    {
        return None;
    }
    let mut inv = vec![!ts.bad[0], ts.rel.new_or([!la[0], la[1]])];
    if ts.input.len() > 8 * ts.latch.len() {
        return ranges(ts, &la[..n], &w, inv, stop);
    }
    let changes: Vec<_> = w
        .iter()
        .map(|a| {
            let b = a[31];
            let nxt = ts.next(b);
            ts.rel.new_xor(b, nxt)
        })
        .collect();
    let mut s = cadical::CaDiCaL::new();
    let mut u = TransysUnroll::new(&*ts);
    u.unroll();
    u.load_trans(&mut s, 0, true);
    u.load_trans(&mut s, 1, true);
    let test = [la[0], la[1], ts.next(la[0]), !ts.bad[0]];
    let mut fail = test.to_vec();
    fail.push(u.lit_next(ts.bad[0], 1));
    if stop() || !s.solve_limited(&fail, 2000)? {
        return None;
    }
    let pc: Vec<_> = la[2..n]
        .iter()
        .map(|&l| Some(l.not_if(!s.sat_value(l)?)))
        .collect::<Option<_>>()?;
    let words = |s: &cadical::CaDiCaL, nxt: bool| {
        w.iter()
            .map(|v| {
                v.iter().fold(0u32, |r, &l| {
                    (r << 1)
                        | u32::from(
                            s.sat_value(if nxt { ts.next(l) } else { l })
                                .unwrap_or(false),
                        )
                })
            })
            .collect::<Vec<_>>()
    };
    let cti = words(&s, false);

    // Exercise different updates by asking for each low bit to flip.
    let mut delta = vec![];
    let mut same = test.to_vec();
    for &l in &pc {
        same.push(l);
        same.push(ts.next(l));
    }
    for change in changes {
        if stop() {
            return None;
        }
        same.push(change);
        if s.solve_limited(&same, 5000) == Some(true) {
            let pre = words(&s, false);
            let post = words(&s, true);
            delta.push(
                post.iter()
                    .zip(pre)
                    .map(|(y, x)| y.wrapping_sub(x))
                    .collect::<Vec<_>>(),
            );
        }
        same.pop();
    }
    let mut enter = test.to_vec();
    enter.extend(pc.iter().map(|&l| ts.next(l)));
    s.add_clause(&pc.iter().map(|&l| !l).collect::<Vec<_>>());
    if delta.is_empty() || stop() || !s.solve_limited(&enter, 5000)? {
        return None;
    }
    let entry = words(&s, true);
    let guard = ts.rel.new_and(std::iter::once(la[0]).chain(pc));
    for candidate in infer(&cti, &entry, &delta)? {
        let predicate = match candidate {
            Relation::Conditional([a, b], [x, y]) => {
                let condition = eq(ts, w[a], w[b]);
                let equal = eq(ts, w[x], w[y]);
                ts.rel.new_or([!condition, equal])
            }
            Relation::Sum(total, parts) => {
                let mut terms = parts.iter().rev();
                let mut sum = w[*terms.next()?].to_vec();
                for &i in terms {
                    sum = add(ts, &sum, w[i]);
                }
                eq(ts, w[total], &sum)
            }
        };
        inv.push(ts.rel.new_or([!guard, predicate]));
    }
    (inv.len() > 2).then_some(inv)
}

// On heavily unrolled relations, infer bounds at the failing control
// location and its immediate predecessors. Do not enumerate all paths.
fn ranges(
    ts: &mut Transys,
    control: &[Lit],
    words: &[&[Lit]],
    mut inv: Vec<Lit>,
    stop: impl Fn() -> bool,
) -> Option<Vec<Lit>> {
    let mut u = TransysUnroll::new(&*ts);
    u.unroll();
    let mut s = cadical::CaDiCaL::new();
    u.load_trans(&mut s, 0, true);
    u.load_trans(&mut s, 1, true);
    let pc = &control[2..];
    let valid = control[0];
    let mut query = vec![
        valid,
        control[1],
        ts.next(valid),
        !ts.bad[0],
        u.lit_next(ts.bad[0], 1),
    ];
    // The all-zero location is usually the entry, with arbitrary data.
    s.add_clause(pc);
    let mut locations = vec![];
    for _ in 0..8 {
        if stop() {
            return None;
        }
        if !s.solve_limited(&query, 5000)? {
            break;
        }
        let loc: Vec<_> = pc
            .iter()
            .map(|&l| Some(l.not_if(!s.sat_value(l)?)))
            .collect::<Option<_>>()?;
        s.add_clause(&loc.iter().map(|&l| !l).collect::<Vec<_>>());
        if locations.is_empty() {
            query.pop();
            query.extend(loc.iter().map(|&l| ts.next(l)));
        }
        locations.push(loc);
    }
    if locations.is_empty() {
        return None;
    }
    for loc in locations {
        let guard = ts.rel.new_and(std::iter::once(valid).chain(loc));
        for &x in words {
            inv.push(ts.rel.new_or([!guard, !x[0]]));
        }
        for &x in words {
            for &y in words {
                if x != y {
                    let lt = greater(ts, y, x);
                    inv.push(ts.rel.new_or([!guard, lt]));
                }
            }
        }
        // Common exclusive and inclusive limits for small indices.
        for &x in words {
            for limit in (1..=7).flat_map(|k| [(1u32 << k) - 1, 1u32 << k]) {
                let bits: Vec<_> = (0..32)
                    .rev()
                    .map(|j| Lit::FALSE.not_if(limit & (1 << j) != 0))
                    .collect();
                let over = greater(ts, x, &bits);
                inv.push(ts.rel.new_or([!guard, !over]));
            }
        }
    }
    Some(inv)
}

#[derive(Debug, PartialEq)]
enum Relation {
    Conditional([usize; 2], [usize; 2]),
    Sum(usize, Vec<usize>),
}

// Keep equations that hold on entry, exclude the failed induction state
// and are conserved by every sampled change, including counter wraparound.
fn infer(cti: &[u32], entry: &[u32], delta: &[Vec<u32>]) -> Option<Vec<Relation>> {
    let (changing, fixed): (Vec<_>, Vec<_>) =
        (0..cti.len()).partition(|&i| delta.iter().any(|d| d[i] != 0));
    let mut candidates = vec![];
    for (pos, &i) in changing.iter().enumerate() {
        for &j in &changing[pos + 1..] {
            if cti[i] == cti[j] || delta.iter().any(|d| d[i] != d[j]) {
                continue;
            }
            for (idx, &k) in fixed.iter().enumerate() {
                for &l in &fixed[idx + 1..] {
                    if cti[k] == cti[l] && (entry[k] != entry[l] || entry[i] == entry[j]) {
                        candidates.push(Relation::Conditional([k, l], [i, j]));
                    }
                }
            }
        }
        // There are at most nine words, so enumerate the nontrivial subsets.
        for mask in 1usize..1 << changing.len() {
            if mask & (1 << pos) != 0 || mask.count_ones() < 2 {
                continue;
            }
            let parts: Vec<_> = changing
                .iter()
                .enumerate()
                .filter_map(|(idx, &j)| (mask & (1 << idx) != 0).then_some(j))
                .collect();
            let conserved =
                |v: &[u32]| v[i] == parts.iter().fold(0u32, |sum, &j| sum.wrapping_add(v[j]));
            if !conserved(cti) && conserved(entry) && delta.iter().all(|d| conserved(d)) {
                candidates.push(Relation::Sum(i, parts));
            }
        }
        if candidates.len() > 14 {
            return None;
        }
    }
    Some(candidates)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn infer_modular_sums_and_reject_nonconserving_updates() {
        let entry = [0, u32::MAX, 1];
        let cti = [1, 1, 1];
        let mut steps = vec![vec![1, 1, 0], vec![1, 0, 1]];
        assert_eq!(
            infer(&cti, &entry, &steps).unwrap(),
            vec![Relation::Sum(0, vec![1, 2])]
        );
        steps.push(vec![1, 1, 1]);
        assert!(infer(&cti, &entry, &steps).unwrap().is_empty());
    }

    #[test]
    fn preserve_equality_only_with_a_stable_guard() {
        let cti = [0, 1, 1, 2];
        let entry = [8, 8, 8, 8];
        let mut steps = vec![vec![u32::MAX, 0, 0, u32::MAX]];
        assert_eq!(
            infer(&cti, &entry, &steps).unwrap(),
            vec![Relation::Conditional([1, 2], [0, 3])]
        );
        steps.push(vec![0, 1, 0, 0]);
        assert!(infer(&cti, &entry, &steps).unwrap().is_empty());
    }
}
