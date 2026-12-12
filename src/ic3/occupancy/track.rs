//! Track a wide state predicate across copies between two register banks.
//! Abstract bits are sufficient conditions. Each bit may be false when
//! its predicate is true. Eliminate both bits before checking induction.
use super::*;

fn hold(ts: &Transys, x: Var) -> Option<Lit> {
    let l = ts.next(x.lit());
    let cs = &ts.rel[l.var()];
    for a in cs {
        if a.len() != 3 || !a.contains(&l) || !a.contains(&!x.lit()) {
            continue;
        }
        let h = *a.iter().find(|t| t.var() != x && t.var() != l.var())?;
        if cs
            .iter()
            .any(|b| b.len() == 3 && b.contains(&!l) && b.contains(&x.lit()) && b.contains(&h))
        {
            return Some(!h);
        }
    }
    None
}

pub(super) struct Bank {
    target: Var,
    hold_a: Lit,
    hold_b: Lit,
    hold_c: Lit,
    mapping: Vec<(Var, Var)>,
    inputs: Vec<Var>,
}

// Group the state bits feeding a property by their hold conditions.
// Look for a second word whose bits each have a distinct copy source.
pub(super) fn bank(ts: &Transys) -> Option<Bank> {
    let bad = ts.rel.fanins([ts.bad[0].var()]);
    let roots: Vec<_> = ts
        .latch()
        .filter(|x| bad.contains(x))
        .map(|x| ts.next(x.lit()).var())
        .collect();
    let cone = ts.rel.fanins(roots);
    let mut gates = vec![];
    for &v in cone.iter() {
        if ts.rel.is_leaf(v) {
            continue;
        }
        let deps = ts.rel.fanins([v]);
        if ts.input().any(|x| deps.contains(&x)) {
            continue;
        }
        let mut groups: Vec<(Lit, Vec<Var>)> = vec![];
        for x in ts.latch().filter(|x| deps.contains(x)) {
            let Some(h) = hold(ts, x) else {
                groups.clear();
                break;
            };
            if let Some((_, g)) = groups.iter_mut().find(|(k, _)| *k == h) {
                g.push(x);
            } else {
                groups.push((h, vec![x]));
            }
            if groups.len() > 2 {
                break;
            }
        }
        if groups.len() != 2 || groups.iter().any(|(_, g)| g.len() < 12) {
            continue;
        }
        groups.sort_by_key(|(_, g)| g.len());
        let (hb, bs) = groups.pop()?;
        let (ha, aa) = groups.pop()?;
        if bs.len() > aa.len() + 4 {
            continue;
        }
        gates.push((bs.len() + aa.len(), v, ha, hb, bs));
    }
    gates.sort_by_key(|(n, v, ..)| std::cmp::Reverse((*n, *v)));
    for (_, target, hold_a, hold_b, bs) in gates {
        let deps: Vec<_> = bs
            .iter()
            .map(|x| ts.rel.fanins([ts.next(x.lit()).var()]))
            .collect();
        let inputs: Vec<_> = ts
            .input()
            .filter(|v| deps.iter().all(|d| d.contains(v)))
            .collect();
        if inputs.len() > 6 {
            continue;
        }
        let mut mapping = vec![];
        let mut hc = None;
        for (&x, dep) in bs.iter().zip(&deps) {
            let mut source = ts
                .latch()
                .filter(|&u| u != x && dep.contains(&u) && !deps.iter().all(|d| d.contains(&u)));
            let Some(c) = source.next() else { break };
            let Some(h) = hold(ts, c) else { break };
            if source.next().is_some() || hc.is_some_and(|y| y != h) {
                break;
            }
            hc = Some(h);
            mapping.push((x, c));
        }
        if mapping.len() == bs.len() {
            return Some(Bank {
                target,
                hold_a,
                hold_b,
                hold_c: hc?,
                mapping,
                inputs,
            });
        }
    }
    None
}

// Enumerate assignments of the few inputs shared by every write cone.
// Keep a mode when enabling the destination guarantees a full copy.
impl Bank {
    fn copy_modes(&self, ts: &Transys, w: &mut Transys) -> Option<Lit> {
        let mut check = ts.clone();
        let mut differences = vec![];
        for &(dst, src) in &self.mapping {
            let driver = ts.next(dst.lit());
            differences.push(check.rel.new_xor(driver, src.lit()));
        }
        let different = check.rel.new_or(differences);
        let mut sat = cadical::CaDiCaL::new();
        check.load_trans(&mut sat, true);
        let mut modes = vec![];
        for mask in 0..1usize << self.inputs.len() {
            let mut q: Vec<_> = self
                .inputs
                .iter()
                .enumerate()
                .map(|(i, &v)| v.lit().not_if(mask >> i & 1 == 0))
                .collect();
            q.extend([!self.hold_b, different]);
            if !sat.solve_limited(&q, 3000)? {
                q.truncate(self.inputs.len());
                modes.push(w.rel.new_and(q));
            }
        }
        if modes.is_empty() {
            return None;
        }
        Some(w.rel.new_or(modes))
    }

    pub(super) fn track(self, ts: &Transys, w: &mut Transys) -> Option<Track> {
        let copy = self.copy_modes(ts, w)?;
        let p = w.new_var();
        let q = w.new_var();
        // Hypothesize P => R(A,B), Q => R(A,C) for source bank C.
        // A write to A may establish Q. This is only a guess about the
        // protocol. The projected invariant must pass verify on the
        // original system even when that guess is wrong.
        let keep = w.rel.new_and([p.lit(), self.hold_b]);
        let take = w.rel.new_and([q.lit(), !self.hold_b, copy]);
        let chosen = w.rel.new_or([keep, take]);
        let next_p = w.rel.new_and([self.hold_a, chosen]);
        let keep_q = w.rel.new_and([self.hold_c, q.lit()]);
        let next_q = w.rel.new_or([!self.hold_a, keep_q]);
        w.add_latch(p, Some(Lit::FALSE), next_p);
        w.add_latch(q, Some(Lit::FALSE), next_q);
        Some(Track { p, q, bank: self })
    }
}

pub(super) struct Track {
    p: Var,
    q: Var,
    bank: Bank,
}
impl Track {
    pub(super) fn substitute(&self, map: &mut [Lit]) {
        map[usize::from(self.bank.target)] = self.p.lit();
    }
    pub(super) fn predicates(&self, ts: &Transys, proof: &mut Transys) -> Option<Vec<(Var, Lit)>> {
        let mut map: Vec<_> = (0..ts.rel.num_var()).map(|i| Var::new(i).lit()).collect();
        for &(b, c) in &self.bank.mapping {
            map[usize::from(b)] = c.lit();
        }
        rebuild(ts, proof, &mut map)?;
        Some(vec![
            (self.p, self.bank.target.lit()),
            (self.q, map[usize::from(self.bank.target)]),
        ])
    }
}
