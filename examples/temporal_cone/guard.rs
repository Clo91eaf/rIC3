//! Enumerate sufficient assignments for an intermediate signal. The outer
//! solver sees just the trigger and environment. Each inner solver checks
//! the actual property with the other inputs and free reset bits symbolic.
use super::{
    Aig, Circuit, Encoding, Instant, Lit, Result, Satif, Unroll, Var, ensure, load, solve,
};
use cadical::CaDiCaL;

pub(super) struct Search {
    pub last: usize,
    pub guard: Lit,
    pub frame: usize,
    pub trials: usize,
    pub limit: i32,
    pub compact: bool,
}

fn index(x: Lit) -> usize {
    usize::from(x.var())
}

// A true AND needs both inputs. For a false AND, justify one false input,
// preferring an existing demand, then the smaller estimated proof tree.
// Shared subgraphs can make this cost an overestimate.
fn justify(d: &Circuit, root: Lit, leaf: impl Fn(usize) -> bool) -> Result<Vec<Lit>> {
    let mut values = vec![false; d.leaves + 1];
    for (i, v) in values.iter_mut().enumerate().skip(1) {
        *v = leaf(i);
    }
    let mut cost = vec![1u32; values.len()];
    cost[0] = 0;
    let read = |v: &[bool], x: Lit| v[index(x)] == x.polarity();
    for &[x, y] in &d.gates {
        let (a, b) = (read(&values, x), read(&values, y));
        values.push(a && b);
        let (l, r) = (cost[index(x)], cost[index(y)]);
        cost.push(match (a, b) {
            (true, true) => l.saturating_add(r),
            (false, false) => l.min(r),
            (true, false) => r,
            (false, true) => l,
        });
    }
    ensure!(read(&values, root), "trigger model failed evaluation");
    let mut needed = vec![false; values.len()];
    needed[index(root)] = true;
    for (i, &[x, y]) in d.gates.iter().enumerate().rev() {
        let gate = d.leaves + 1 + i;
        if !needed[gate] {
            continue;
        }
        if values[gate] {
            needed[index(x)] = true;
            needed[index(y)] = true;
        } else {
            let reason = [x, y]
                .into_iter()
                .filter(|&x| !read(&values, x))
                .min_by_key(|&x| (!needed[index(x)], cost[index(x)]))
                .unwrap();
            needed[index(reason)] = true;
        }
    }
    Ok((1..=d.leaves)
        .filter(|&i| needed[i])
        .map(|i| Var::new(i).lit().not_if(!values[i]))
        .collect())
}

impl Search {
    pub(super) fn run(&self, a: &Aig, t: Instant) -> Result<bool> {
        let circuit = || Circuit {
            leaves: a.latchs.len() + (self.last + 1) * a.inputs.len(),
            ..Default::default()
        };
        let mut d = circuit();
        let mut query = Unroll::new(a);
        query.target = self.guard;
        let mut frames = query.run(&mut d, self.last, false);
        // Demand the trigger at its own frame and constraints up to LAST.
        let root = frames[self.frame].bad;
        frames[self.last].bad = root;
        let encoding = Encoding::new(&d, &frames, self.compact);
        let mut outer = CaDiCaL::new();
        let map = load(&d, &frames, &encoding, &mut outer);
        let symbol = |x: Lit| map[index(x)].not_if(!x.polarity());
        for trial in 0..self.trials {
            let answer = outer.solve_limited(&[symbol(root)], self.limit);
            println!(
                "trigger {trial} {answer:?} seconds {:.6}",
                t.elapsed().as_secs_f64()
            );
            if answer != Some(true) {
                break;
            }
            let cube = justify(&d, root, |i| {
                encoding.used[i] && outer.sat_value(map[i]).unwrap_or(false)
            })?;
            let mut pins = vec![Lit::NONE; d.leaves];
            for &l in &cube {
                pins[index(l) - 1] = Lit::constant(l.polarity());
            }
            let mut branch = Unroll::new(a);
            branch.pins = &pins;
            let mut local = circuit();
            let mut path = branch.run(&mut local, self.last, false);
            // Preserve values of pinned reset leaves in the SAT witness.
            // Pinned inputs already appear as constants in Frame::inputs.
            path[0]
                .constraints
                .extend(cube.iter().copied().filter(|&l| index(l) <= a.latchs.len()));
            let enc = Encoding::new(&local, &path, self.compact);
            let live = enc.used[local.leaves + 1..].iter().filter(|&&x| x).count();
            let result = solve(a, &local, &path, &enc, self.limit, t, CaDiCaL::new())?;
            println!(
                "branch {trial} pins {} live {live} bad {result:?} seconds {:.6}",
                cube.len(),
                t.elapsed().as_secs_f64()
            );
            if result == Some(true) {
                return Ok(true);
            }
            // Even an inconclusive branch may be skipped in this search
            // for a witness. No negative result is a safety verdict.
            if cube.is_empty() {
                break;
            }
            outer.add_clause(&cube.iter().map(|&l| !symbol(l)).collect::<Vec<_>>());
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn justification_forces_the_trigger_for_every_completion() {
        let mut d = Circuit {
            leaves: 3,
            ..Default::default()
        };
        let [x, y, z] = [1, 2, 3].map(|i| Var::new(i).lit());
        let left = d.and(x, !y);
        let right = d.and(!x, z);
        let root = d.and(!left, !right);
        let eval = |m: usize| !(matches!(m & 3, 1) || (m & 5 == 4));
        for mask in 0..8 {
            let sample = |j: usize| mask & (1 << (j - 1)) != 0;
            let cube = justify(&d, root.not_if(!eval(mask)), sample).unwrap();
            assert!(cube.iter().all(|&x| sample(index(x)) == x.polarity()));
            for alt in 0..8 {
                if cube
                    .iter()
                    .all(|&x| (alt & (1 << (index(x) - 1)) != 0) == x.polarity())
                {
                    assert_eq!(eval(mask), eval(alt));
                }
            }
        }
        assert!(justify(&d, Lit::TRUE, |_| false).unwrap().is_empty());
        assert!(justify(&d, Lit::FALSE, |_| true).is_err());
    }

    #[test]
    fn pinned_reset_bit_and_input_replay_at_their_original_times() {
        let mut a = Aig::new();
        let x = a.new_input().lit();
        let y = a.new_input().lit();
        let r = a.new_latch(Lit::FALSE, None).lit();
        let gate = a.new_and_node(r, !x);
        let saved = a.new_latch(gate, Some(Lit::FALSE)).lit();
        let bad = a.new_and_node(saved, y);
        a.bads.push(bad);
        let mut search = Search {
            last: 1,
            guard: gate,
            frame: 0,
            trials: 8,
            limit: 1000,
            compact: true,
        };
        assert!(search.run(&a, Instant::now()).unwrap());
        search.guard = !gate;
        assert!(!search.run(&a, Instant::now()).unwrap());
        search.guard = gate;
        a.constraints.push(!y);
        assert!(!search.run(&a, Instant::now()).unwrap());
    }
}
