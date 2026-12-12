//! Independent check of Certifaiger's combinational induction obligation.
//! No state list or transition graph from the engine is used here.
//! SAT establishes the necessary conditions on a hypothetical violation.
//! We then enumerate the actual predicate and evaluate the original AIG
//! for every remaining input. An unsupported shape returns unknown.
use super::{Miter, index};
use logicrs::satif::Satif;
use logicrs::{Lit, Var};
use std::collections::{HashMap, HashSet};

// Check that a relabeling of the current predicate gives the next
// predicate. Both polarities and the full gate structure must agree.
fn shifted(m: &Miter, old: u32, new: u32, shift: usize) -> Option<()> {
    let mut visited = HashSet::new();
    let mut stack = vec![(old, new)];
    while let Some((x, y)) = stack.pop() {
        if x % 2 != y % 2 {
            return None;
        }
        let (i, j) = (index(x), index(y));
        if i <= m.n || j <= m.n {
            if i > m.n || j > m.n || j != if i == 0 { 0 } else { i + shift } {
                return None;
            }
        } else if visited.insert((i, j)) {
            let mut a = m.gates[i];
            let mut b = m.gates[j];
            a.sort_unstable();
            b.sort_unstable();
            stack.extend(a.into_iter().zip(b));
        }
    }
    Some(())
}
pub(super) fn check(m: &Miter) -> Option<()> {
    let eq = m.forced();
    let n = eq.len();
    let end = *eq.keys().max()?;
    let shift = end / 2;
    let width = shift.checked_sub(n)?;
    if n == 0
        || width == 0
        || width > 128
        || end != shift * 2
        || !(end - n + 1..=end).all(|j| eq.contains_key(&j))
    {
        return None;
    }
    // Use the two tallest ANDs with a state literal as hints. The
    // checks below establish every implication even for a wrong hint.
    let mut height = vec![0; m.gates.len()];
    let pair = |x: u32| m.gates[index(x)];
    let mut hints = [(0usize, 0u32, 0u32); 2];
    let cone = m.cone([m.root].into_iter());
    for &i in &cone {
        let [a, b] = m.gates[i];
        height[i] = 1 + height[index(a)].max(height[index(b)]);
        for (x, y) in [(a, b), (b, a)] {
            let j = index(x);
            if j == 0 || j > end || (j - 1) % shift < width {
                continue;
            }
            let id = (j - 1) / shift;
            if height[index(y)] > hints[id].0 {
                hints[id] = (height[index(y)], 2 * i as u32, x);
            }
        }
    }
    let [(_, first, l), (_, second, ln)] = hints;
    let old = pair(first).into_iter().find(|&x| x != l)? ^ 1;
    let new = pair(second).into_iter().find(|&x| x != ln)? ^ 1;
    if index(old) <= m.n || index(new) <= m.n || !eq.contains_key(&index(ln)) {
        return None;
    }
    shifted(m, old, new, shift)?;
    let good = cone.iter().find_map(|&i| {
        let [x, y] = m.gates[i];
        if x == second ^ 1 {
            Some(y)
        } else if y == second ^ 1 {
            Some(x)
        } else {
            None
        }
    })?;
    // Cut the two membership signals. Keeping them free weakens the
    // obligation. Prove that any model must use a current member, a
    // live successor and one input, and that a good next member is
    // incompatible with the output being true.
    let mut used = vec![false; m.gates.len()];
    used[index(m.root)] = true;
    let mut s = cadical::CaDiCaL::new();
    s.new_var_to(Var::new(m.n));
    s.add_clause(&[Lit::TRUE]);
    for &i in cone.iter().rev() {
        if used[i] && i != index(old) && i != index(new) {
            for x in m.gates[i] {
                used[index(x)] = true;
            }
        }
    }
    let mut map = vec![Lit::FALSE; m.gates.len()];
    for (i, v) in map.iter_mut().enumerate().take(m.n + 1).skip(1) {
        *v = Var::new(i).lit();
    }
    let read = |env: &[Lit], x: u32| env[index(x)].not_if(x & 1 != 0);
    for &i in &cone {
        if !used[i] {
            continue;
        }
        let z = s.new_var().lit();
        map[i] = z;
        if i == index(old) || i == index(new) {
            continue;
        }
        let [a, b] = m.gates[i].map(|x| read(&map, x));
        s.add_clause(&[!z, a]);
        s.add_clause(&[!z, b]);
        s.add_clause(&[z, !a, !b]);
    }
    if [old, new, good, ln].iter().any(|&x| !used[index(x)]) {
        return None;
    }
    s.add_clause(&[read(&map, m.root)]);
    let mut both = |a: Lit, b: Lit| {
        let z = s.new_var().lit();
        s.add_clause(&[!z, a]);
        s.add_clause(&[!z, b]);
        s.add_clause(&[z, !a, !b]);
        z
    };
    let mut one = Lit::FALSE;
    let mut many = Lit::FALSE;
    for &x in &map[1..=width] {
        let two = both(one, x);
        many = !both(!many, !two);
        one = !both(!one, !x);
    }
    for query in [
        vec![!read(&map, old)],
        vec![!read(&map, ln)],
        vec![!one],
        vec![many],
        vec![read(&map, new), read(&map, good)],
    ] {
        if s.solve_limited(&query, 100000)? {
            return None;
        }
    }
    // Each next variable has a forced value in terms of the current
    // state and control inputs. The extra condition "good" reads only
    // successor variables, so both can be evaluated without a SAT model.
    let rhs = m.cone(eq.values().copied());
    for v in rhs
        .iter()
        .flat_map(|&i| m.gates[i])
        .chain(eq.values().copied())
    {
        if (shift + 1..=m.n).contains(&index(v)) {
            return None;
        }
    }
    let gc = m.cone([good].into_iter());
    for v in gc.iter().flat_map(|&i| m.gates[i]).chain([good]) {
        if (1..=m.n).contains(&index(v)) && !eq.contains_key(&index(v)) {
            return None;
        }
    }
    enumerate(m, old, width, n, &eq, &rhs, ln, good, &gc)
}
// Expand a positive AND inline and branch on a complemented AND.
// Reject partial assignments instead of silently choosing missing bits.
fn unpack(m: &Miter, old: u32, first: usize, n: usize) -> Option<HashSet<Vec<u64>>> {
    let mut result = HashSet::new();
    let blank = vec![0u64; n.div_ceil(64)];
    let mut todo = vec![(vec![old], blank.clone(), blank)];
    let mut count = 0u64;
    while let Some((mut work, mut known, mut value)) = todo.pop() {
        let mut dead = false;
        while let Some(x) = work.pop() {
            count += 1;
            if count > 8_000_000_000 {
                return None;
            }
            let i = index(x);
            if i == 0 {
                if x == 0 {
                    dead = true;
                    break;
                }
            } else if i <= m.n {
                let j = i.checked_sub(first)?;
                if j >= n {
                    return None;
                }
                let bit = 1u64 << (j % 64);
                let target = if x & 1 == 0 { bit } else { 0 };
                if known[j / 64] & bit != 0 && value[j / 64] & bit != target {
                    dead = true;
                    break;
                }
                known[j / 64] |= bit;
                value[j / 64] |= target;
            } else {
                let [a, b] = m.gates[i];
                if x & 1 == 0 {
                    work.extend([a, b]);
                } else {
                    let mut other = work.clone();
                    other.push(b ^ 1);
                    todo.push((other, known.clone(), value.clone()));
                    work.push(a ^ 1);
                }
            }
        }
        if dead {
            continue;
        }
        if known.iter().map(|x| x.count_ones() as usize).sum::<usize>() != n {
            return None;
        }
        result.insert(value);
        if result.len() > 5_000_000 {
            return None;
        }
    }
    println!("unpacked {count} literals for {} states", result.len());
    Some(result)
}
// One lane per input choice, with every gate taken directly from
// the miter. Verify membership and the residual condition on all
// successors that passed the SAT-proved necessary condition.
fn enumerate(
    m: &Miter,
    old: u32,
    width: usize,
    n: usize,
    eq: &HashMap<usize, u32>,
    rhs: &[usize],
    ln: u32,
    good: u32,
    gc: &[usize],
) -> Option<()> {
    let states = unpack(m, old, width + 1, n)?;
    let clock = std::time::Instant::now();
    let mut env = vec![0u128; 2 * (rhs.iter().chain(gc).copied().max().unwrap_or(0).max(m.n) + 1)];
    env[1] = !0;
    let read = |e: &[u128], x: u32| e[x as usize];
    for j in 1..=width {
        env[2 * j] = 1u128 << (j - 1);
        env[2 * j + 1] = !env[2 * j];
    }
    let dst = width + n + width + 1;
    let mut out = vec![0u64; n.div_ceil(64)];
    let next = (dst..dst + n).map(|j| eq[&j] as usize).collect::<Vec<_>>();
    let mask = u128::MAX >> (128 - width);
    let gate = |&i: &usize| {
        let [x, y] = m.gates[i];
        (2 * i, x as usize, y as usize)
    };
    let logic = rhs.iter().map(gate).collect::<Vec<_>>();
    let property = gc.iter().map(gate).collect::<Vec<_>>();
    let mut edges = 0u64;
    for (num, v) in states.iter().enumerate() {
        if num % 250_000 == 0 {
            println!("verified {num} in {:?}", clock.elapsed());
        }
        for j in 0..n {
            let x = 0u128.wrapping_sub((v[j / 64] >> (j % 64) & 1) as u128);
            let t = 2 * (width + j + 1);
            env[t] = x;
            env[t + 1] = !x;
        }
        for &(i, x, y) in &logic {
            let z = env[x] & env[y];
            env[i] = z;
            env[i + 1] = !z;
        }
        for (j, &x) in next.iter().enumerate() {
            let z = env[x];
            env[2 * (dst + j)] = z;
            env[2 * (dst + j) + 1] = !z;
        }
        let mut lanes = read(&env, ln) & mask;
        for &(i, x, y) in &property {
            let z = env[x] & env[y];
            env[i] = z;
            env[i + 1] = !z;
        }
        if lanes & !read(&env, good) != 0 {
            return None;
        }
        while lanes != 0 {
            let k = lanes.trailing_zeros();
            lanes &= lanes - 1;
            out.fill(0);
            for j in 0..n {
                out[j / 64] |= (((env[2 * (dst + j)] >> k) as u64) & 1) << (j % 64);
            }
            if !states.contains(&out) {
                return None;
            }
            edges += 1;
        }
    }
    println!(
        "Enumerated all {edges} live successors in {:?}",
        clock.elapsed()
    );
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obligation(invert: bool) -> Miter {
        // x is the control, l is the live flag and p is payload.
        // l' = x & l. The only live member is (l,p) = (1,0).
        let mut gates = vec![[0, 0]; 7];
        let mut and = |a, b| {
            gates.push([a, b]);
            2 * (gates.len() as u32 - 1)
        };
        let (x, l, p, nl, np) = (2, 4, 6, 10, 12);
        let cur = and(l, p ^ 1);
        let next = and(nl, np ^ 1);
        let outside = and(l, cur ^ 1);
        let escape = and(nl, next ^ 1);
        let bad = and(nl, np);
        let safe = and(escape ^ 1, bad ^ 1);
        let mut root = and(outside ^ 1, safe ^ 1);
        let update = and(x, l);
        for (a, b) in [(nl, update), (np, p ^ u32::from(invert))] {
            let forward = and(a, b ^ 1);
            let reverse = and(a ^ 1, b);
            let same = and(forward ^ 1, reverse ^ 1);
            root = and(root, same);
        }
        Miter { gates, root, n: 6 }
    }

    #[test]
    fn reject_a_transition_out_of_the_enumerated_set() {
        assert!(check(&obligation(false)).is_some());
        assert!(check(&obligation(true)).is_none());
    }

    #[test]
    fn reject_partial_members_and_incorrect_renamings() {
        let m = obligation(false);
        assert!(unpack(&m, 4, 2, 2).is_none());
        assert!(shifted(&m, 14, 16, 3).is_some());
        assert!(shifted(&m, 14, 17, 3).is_none());
        assert!(shifted(&m, 14, 16, 2).is_none());
    }
}
