//! Compare the word differences of two equality tests under a fixed
//! choice of data-path muxes. A match yields a conditional implication,
//! not an assumption about which updates the circuit implements.
use super::{And, Circuit, Polynomial, ordered, same_zero_test};
use crate::transys::{Transys, TransysIf};
use logicrs::{Lit, Var};
use std::collections::BTreeSet;

fn rewrite(map: &[Lit], x: Lit) -> Lit {
    map[usize::from(x.var())].not_if(!x.polarity())
}

impl Circuit {
    // Replace fixed signals and simplify the affected ANDs. Share the
    // output circuit across frames, but allocate fresh primary inputs.
    fn fold(&self, map: &mut [Lit], out: &mut Circuit) {
        for (i, &gate) in self.gates.iter().enumerate() {
            let Some((a, b)) = gate else { continue };
            if map[i].var().is_constant() {
                continue;
            }
            let a = rewrite(map, a);
            let b = rewrite(map, b);
            map[i] = if a == Lit::FALSE || b == Lit::FALSE || a == !b {
                Lit::FALSE
            } else if a == Lit::TRUE || a == b {
                b
            } else if b == Lit::TRUE {
                a
            } else {
                let x = Var::new(out.gates.len()).lit();
                out.gates.push(Some((a, b)));
                x
            };
        }
    }

    fn specialized(
        &self,
        t: &Transys,
        guards: &[Lit],
        bits: &[And],
        next: bool,
    ) -> Option<Polynomial> {
        let mut out = Circuit {
            gates: vec![None; self.gates.len()],
        };
        let identity = || {
            (0..self.gates.len())
                .map(|i| Var::new(i).lit())
                .collect::<Vec<_>>()
        };
        let mut map = identity();
        for &l in guards {
            if l.var().is_constant() {
                return None;
            }
            map[usize::from(l.var())] = Lit::constant(l.polarity());
        }
        self.fold(&mut map, &mut out);
        if next {
            let mut z = identity();
            for v in t.latch() {
                z[usize::from(v)] = rewrite(&map, t.next(v.lit()));
            }
            for v in t.input() {
                z[usize::from(v)] = Var::new(out.gates.len()).lit();
                out.gates.push(None);
            }
            self.fold(&mut z, &mut out);
            map = z;
        }
        // Shift both words left by 64-width. Now the difference vanishes
        // modulo 2^64 exactly when the compared words are equal.
        let mut cols = vec![(Lit::TRUE, Lit::FALSE); 64 - bits.len()];
        cols.extend(
            bits.iter()
                .map(|&(a, b)| (rewrite(&map, a), rewrite(&map, b))),
        );
        out.expand(&cols, 200000, 40000, 64)
    }

    // Traverse mux arms, stopping at XORs to avoid walking the adders.
    fn selectors(&self, t: &Transys, regs: &[Lit]) -> Option<Vec<Lit>> {
        let mut stack = regs.iter().map(|&x| t.next(x).var()).collect::<Vec<_>>();
        let mut seen = BTreeSet::new();
        let mut sels = BTreeSet::new();
        while let Some(v) = stack.pop() {
            if !seen.insert(v) {
                continue;
            }
            if seen.len() > 5000 || sels.len() > 24 {
                return None;
            }
            let Some((a, b)) = self.gate(v.lit()) else {
                continue;
            };
            if let (Some((p, q)), Some((r, s))) = (self.gate(!a), self.gate(!b)) {
                if ordered(!p, !q) == (r, s) {
                    continue;
                }
                if let Some((c, x, y)) = [(p, q), (q, p)].into_iter().find_map(|(c, x)| {
                    if !c == r {
                        Some((c, x, s))
                    } else if !c == s {
                        Some((c, x, r))
                    } else {
                        None
                    }
                }) {
                    sels.insert(c.var().lit());
                    stack.extend([x.var(), y.var()]);
                    continue;
                }
            }
            stack.extend([a.var(), b.var()]);
        }
        Some(sels.into_iter().collect())
    }
}

pub(crate) struct Guarded {
    circuit: Circuit,
    bits: Vec<And>,
    current: Polynomial,
    pub total: Lit,
    pub exit: Lit,
    pub low: [Lit; 2],
    pub residual: Vec<Lit>,
    pub control: Vec<Lit>,
    pub selectors: Vec<Lit>,
}

impl Guarded {
    pub(crate) fn read(t: &Transys) -> Option<Self> {
        // Three 64-bit words, one 32-bit word, and a short controller.
        if !(226..=240).contains(&t.latch.len()) {
            return None;
        }
        let circuit = Circuit::read(t)?;
        let mut leaves = BTreeSet::new();
        for v in t.latch().chain(t.input()) {
            if v.is_constant() || circuit.gate(v.lit()).is_some() || !leaves.insert(v) {
                return None;
            }
        }
        // Unclassified free variables would need fresh copies at frame 1.
        if circuit.gates.iter().skip(1).filter(|g| g.is_none()).count() != leaves.len() {
            return None;
        }
        let mut tests = vec![];
        for i in 1..circuit.gates.len() {
            let x = Var::new(i).lit();
            if let Some(bits) = circuit.columns(x, 62) {
                tests.push((x, bits));
                if tests.len() > 2 {
                    return None;
                }
            }
        }
        let [(total, bits), (exit, other)] = <[_; 2]>::try_from(tests).ok()?;
        let l: Vec<_> = t.latch().map(|v| v.lit()).collect();
        // Try odd first and second words. Their low bits become explicit
        // predicates in the invariant, not global restrictions on states.
        let low = [l[63], l[127]];
        let selectors = circuit.selectors(t, &l[..224])?;
        let current = circuit.specialized(t, &low, &bits, false)?;
        let residual = l[128..192].to_vec();
        let mut zero = low.to_vec();
        zero.extend(residual.iter().map(|x| !*x));
        // The exit equality follows when the residual is zero. Check this
        // on the gate definitions, including any carries and sign bits.
        let p = circuit.specialized(t, &zero, &bits, false)?;
        let q = circuit.specialized(t, &zero, &other, false)?;
        if !same_zero_test(&p, &q) {
            return None;
        }
        Some(Self {
            circuit,
            bits,
            current,
            total,
            exit,
            low,
            residual,
            control: l[224..].to_vec(),
            selectors,
        })
    }

    // Input-only cones may include a large multiplier in the entry guard.
    // The controller can conservatively consider either outcome. Keep the
    // full gate definitions for polynomial checks and the proof circuit.
    pub(crate) fn input_cones(&self, t: &Transys) -> Vec<bool> {
        let mut pure = vec![false; t.rel.num_var()];
        for v in t.input() {
            pure[usize::from(v)] = true;
        }
        for (i, &gate) in self.circuit.gates.iter().enumerate() {
            if let Some((a, b)) = gate {
                pure[i] = pure[usize::from(a.var())] && pure[usize::from(b.var())];
            }
        }
        pure
    }

    pub(crate) fn step(&self, t: &Transys, guards: &[Lit], assume: bool) -> Option<()> {
        // The stored difference is conditional on both low bits.
        if assume && !self.low.iter().all(|x| guards.contains(x)) {
            return None;
        }
        let p = self.circuit.specialized(t, guards, &self.bits, true)?;
        (p.is_empty() || (assume && same_zero_test(&self.current, &p))).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::Wrapping;

    #[test]
    fn hold_and_clear_require_different_guards() {
        let mut t = Transys::new();
        let q = t.new_var();
        let en = t.new_var();
        t.add_input(en);
        let next = t.rel.new_and([q.lit(), en.lit()]);
        t.add_latch(q, None, next);
        let d = Circuit::read(&t).unwrap();
        let bits = [(!q.lit(), Lit::FALSE)];
        let value = |guards: &[Lit], next| d.specialized(&t, guards, &bits, next).unwrap();
        let current = value(&[], false);
        assert_eq!(current, Polynomial::from([(vec![q], Wrapping(1u64 << 63))]));
        assert_eq!(current, value(&[en.lit()], true));
        assert_ne!(current, value(&[], true));
        assert!(value(&[!en.lit()], true).is_empty());
        assert!(value(&[!next], true).is_empty());
    }

    #[test]
    fn comparing_updated_register_to_fresh_input_is_not_a_tautology() {
        let mut t = Transys::new();
        let q = t.new_var();
        let input = t.new_var();
        t.add_input(input);
        t.add_latch(q, None, input.lit());
        let d = Circuit::read(&t).unwrap();
        let bits = [(!q.lit(), input.lit())];
        let p = d.specialized(&t, &[], &bits, true).unwrap();
        assert_eq!(p.len(), 2);
        assert!(p.contains_key(&vec![input]));
        assert!(!p.contains_key(&vec![q]));
        let fixed = d.specialized(&t, &[!input.lit()], &bits, true).unwrap();
        assert_eq!(fixed.len(), 1);
        assert!(!fixed.contains_key(&vec![input]));
    }
}
