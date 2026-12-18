//! Check a family of stimulus traces from reset. Only the constraints up
//! to and including the first failure matter. A later invalid input must
//! not hide an earlier counterexample.
use super::{
    Aig, Bounded, Circuit, Encoding, Lit, Result, Satif, Unroll, Var, ensure, load, replay_from,
};
use cadical::CaDiCaL;

// A constraint can fix a signal from a much earlier frame. Keep the
// original constraint as a condition on this prefix. Use its consequences
// only for the current bad output and subsequent expansion. In particular
// never edit the DAG used by shorter prefixes, or the input replay.
#[derive(Default)]
pub(super) struct Facts(Vec<i8>);

impl Facts {
    pub(super) fn read(&self, l: Lit) -> Lit {
        match self.0.get(usize::from(l.var())) {
            Some(1) => Lit::constant(l.polarity()),
            Some(-1) => Lit::constant(!l.polarity()),
            _ => l,
        }
    }

    pub(super) fn assume(&mut self, d: &Circuit, constraints: &[Lit]) {
        self.0.resize(d.leaves + d.gates.len() + 1, 0);
        let mut stack = constraints.to_vec();
        while let Some(l) = stack.pop() {
            let i = usize::from(l.var());
            if i == 0 || self.0[i] != 0 {
                continue;
            }
            self.0[i] = if l.polarity() { 1 } else { -1 };
            if i <= d.leaves {
                continue;
            }
            let [a, b] = d.gates[i - d.leaves - 1];
            if l.polarity() {
                stack.extend([a, b]);
            } else if self.read(a) == Lit::TRUE {
                stack.push(!b);
            } else if self.read(b) == Lit::TRUE {
                stack.push(!a);
            }
        }
    }
}

pub(super) fn pins(a: &Aig, last: usize, pattern: &str) -> Result<Vec<Lit>> {
    let mut pins = vec![Lit::NONE; a.latchs.len()];
    let mut lines = pattern.lines();
    for k in 0..=last {
        let line = lines
            .next()
            .ok_or_else(|| anyhow::anyhow!("missing frame {k}"))?;
        ensure!(
            line.len() == a.inputs.len(),
            "wrong input count at frame {k}"
        );
        for b in line.bytes() {
            pins.push(match b {
                b'0' => Lit::FALSE,
                b'1' => Lit::TRUE,
                b'?' => Lit::NONE,
                _ => anyhow::bail!("expected 0, 1 or ? at frame {k}"),
            });
        }
    }
    ensure!(lines.next().is_none(), "unexpected frames after {last}");
    Ok(pins)
}

pub(super) fn search(
    a: &Aig,
    d: &mut Circuit,
    last: usize,
    pins: &[Lit],
    limit: i32,
    propagate: bool,
) -> Result<Option<bool>> {
    let mut unroll = Unroll::new(a);
    unroll.pins = pins;
    unroll.facts = propagate.then(Facts::default);
    let mut frames = unroll.run(d, last, false);
    // F[k] = legal[k] AND (bad[k] OR F[k+1]). Drain the constraints
    // because load() would otherwise assert them for the entire trace.
    let mut goal = Lit::FALSE;
    for frame in frames.iter_mut().rev() {
        goal = !d.and(!frame.bad, !goal);
        for c in frame.constraints.drain(..) {
            goal = d.and(goal, c);
        }
    }
    frames[last].bad = goal;
    let enc = Encoding::new(d, &frames, true);
    let live = enc.used[d.leaves + 1..].iter().filter(|x| **x).count();
    println!("trace gates {} live {live}", d.gates.len());
    if goal == Lit::FALSE {
        return Ok(Some(false));
    }
    let mut solver = CaDiCaL::new();
    let map = load(d, &frames, &enc, &mut solver);
    let read = |l: Lit| map[usize::from(l.var())].not_if(!l.polarity());
    let result = solver.query(read(goal), limit);
    if result == Some(true) {
        let value = |l: Lit| {
            l.try_constant()
                .unwrap_or_else(|| solver.sat_value(read(l)).unwrap_or(false))
        };
        let initial = a
            .latchs
            .iter()
            .enumerate()
            .map(|(i, r)| value(r.init.unwrap_or(Var::new(i + 1).lit())))
            .collect::<Vec<_>>();
        let inputs = frames
            .iter()
            .map(|f| f.inputs.iter().copied().map(value).collect())
            .collect::<Vec<_>>();
        ensure!(
            replay_from(a, &initial, &inputs, 0) == Some(true),
            "bad prefix failed simulation"
        );
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(a: &Aig, last: usize, pattern: &str) -> bool {
        let pins = pins(a, last, pattern).unwrap();
        let mut d = Circuit {
            leaves: pins.len(),
            ..Default::default()
        };
        let plain = search(a, &mut d, last, &pins, 1000, false)
            .unwrap()
            .unwrap();
        let mut reduced = Circuit {
            leaves: pins.len(),
            ..Default::default()
        };
        let with_units = search(a, &mut reduced, last, &pins, 1000, true)
            .unwrap()
            .unwrap();
        assert_eq!(plain, with_units, "{pattern}");
        plain
    }

    #[test]
    fn delayed_constraints_match_concrete_prefixes_for_every_three_frame_pattern() {
        let mut a = Aig::new();
        let x = a.new_input().lit();
        let y = a.new_input().lit();
        let both = a.new_and_node(x, y);
        let previous = a.new_latch(both, Some(Lit::FALSE)).lit();
        let valid = a.new_and_node(previous, !x);
        a.constraints.push(!valid);
        let bad = a.new_and_node(previous, !y);
        a.bads.push(bad);
        for mut code in 0..729 {
            let symbols = [(); 6].map(|_| {
                let c = ['0', '1', '?'][code % 3];
                code /= 3;
                c
            });
            let expected = (0..64).any(|bits| {
                let concrete = std::array::from_fn::<_, 6, _>(|i| bits & (1 << i) != 0);
                if !symbols
                    .iter()
                    .zip(concrete)
                    .all(|(&c, b)| c == '?' || (c == '1') == b)
                {
                    return false;
                }
                let mut prev = false;
                for pair in concrete.chunks_exact(2) {
                    let (x, y) = (pair[0], pair[1]);
                    if prev && !x {
                        return false;
                    }
                    if prev && !y {
                        return true;
                    }
                    prev = x && y;
                }
                false
            });
            let rows = symbols
                .chunks_exact(2)
                .map(|pair| pair.iter().collect::<String>())
                .collect::<Vec<_>>();
            assert_eq!(check(&a, 2, &rows.join("\n")), expected);
        }
    }

    #[test]
    fn prefix_includes_current_constraints_and_ignores_future_ones() {
        let mut a = Aig::new();
        let x = a.new_input().lit();
        let y = a.new_input().lit();
        a.constraints.push(x);
        a.bads.push(y);
        assert!(check(&a, 1, "1?\n00"));
        assert!(check(&a, 1, "11\n00"));
        assert!(!check(&a, 1, "01\n11"));
        assert!(!check(&a, 1, "10\n01"));
        assert!(check(&a, 1, "10\n??"));
    }

    #[test]
    fn a_free_reset_and_two_input_frames_share_the_same_state() {
        let mut a = Aig::new();
        let x = a.new_input().lit();
        let q = a.new_latch(x, None).lit();
        let bad = a.new_and_node(q, !x);
        a.bads.push(bad);
        assert!(check(&a, 0, "0"));
        assert!(!check(&a, 1, "1\n1\n"));
        assert!(check(&a, 1, "1\n?"));
        for s in ["1", "1\nX", "1\n01", "0\n?\n0"] {
            assert!(pins(&a, 1, s).is_err());
        }
    }
}
