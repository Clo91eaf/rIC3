//! Share the abstract transition relation across backward targets. The
//! excluded set only grows. A target and the clauses blocking its cases
//! are temporary, so guard both with the same fresh activation literal.
use super::{
    CaDiCaL, CaseMap, Cone, Lit, Query, Refutations, Satif, TransysIf, Var, Window, assigned,
    extend_cones, idx, projection, propagate,
    units::{Snapshot, Units},
};
use std::collections::HashMap;

// Gate numbers in each frame survive appending a new target. Flat indices
// into the two-frame window do not.
type Gate = (usize, usize);
type Names = HashMap<Gate, Lit>;

pub(super) struct Shared {
    solver: CaDiCaL,
    projected: Names,
    original: Names,
    guards: Vec<Lit>,
    units: Units,
    // Reuse the allocation across targets. Each new case solver still
    // clears its predecessor's variable numbers via CaseMap::reset.
    map: CaseMap,
    snapshots: HashMap<Vec<Lit>, Snapshot>,
    bytes: usize,
    initial: usize,
    stride: usize,
}

fn name(names: &Names, w: &Window, x: Lit) -> Option<Lit> {
    let i = idx(x);
    Some(
        names
            .get(&(i / w.stride, i % w.stride))?
            .not_if(!x.polarity()),
    )
}

impl Shared {
    fn remember(&mut self, key: &[Lit], entry: Snapshot) {
        let bytes = entry.bytes() + size_of_val(key);
        if self.bytes + bytes <= 192 << 20 {
            self.bytes += bytes;
            self.snapshots.insert(key.to_vec(), entry);
        }
    }

    pub(super) fn new(w: &Window, query: Query, cones: &mut Vec<Cone>) -> Option<Self> {
        let (mut clauses, guards) = w.abstraction(query, cones, true);
        let outputs = clauses.iter().map(|c| idx(*c.last().unwrap())).collect();
        let mut ids = vec![Var::CONST; w.stride * 2];
        let mut reverse = vec![0];
        let mut rename = |l: Lit| {
            let v = &mut ids[idx(l)];
            if v.is_constant() {
                *v = Var::new(reverse.len());
                reverse.push(idx(l));
            }
            v.lit().not_if(!l.polarity())
        };
        for l in clauses.iter_mut().flatten() {
            *l = rename(*l);
        }

        // New obligations mention control predicates and sampled latch bits.
        // Preserve these interfaces across variable elimination in both frames.
        let mut keys = vec![];
        let mut pins = vec![];
        for frame in 0..=1 {
            for l in [Lit::TRUE, w.ts.bad[0]]
                .into_iter()
                .chain(guards.iter().copied())
                .chain(w.ts.latch().map(|v| v.lit()))
            {
                let x = w.at(l, frame);
                keys.push((idx(x) / w.stride, idx(x) % w.stride));
                pins.push(rename(x.var().lit()));
            }
        }
        let original = keys.iter().copied().zip(pins.iter().copied()).collect();
        let count = reverse.len();
        let units = Units::new(&clauses, reverse, outputs);
        let solver = projection::shared(clauses, &mut pins, count)?;
        Some(Self {
            solver,
            projected: keys.into_iter().zip(pins).collect(),
            original,
            guards,
            units,
            map: CaseMap::default(),
            snapshots: HashMap::new(),
            bytes: 0,
            initial: w.stride,
            stride: w.stride,
        })
    }

    fn append(&mut self, w: &Window) -> Option<()> {
        let mut clause = vec![];
        for frame in 0..=1 {
            for i in self.stride..w.stride {
                self.projected
                    .insert((frame, i), self.solver.new_var().lit());
                for c in &w.ts.rel[Var::new(i)] {
                    clause.clear();
                    for &l in c {
                        clause.push(name(&self.projected, w, w.at(l, frame))?);
                    }
                    self.solver.add_clause(&clause);
                }
            }
        }
        self.units.advance(self.stride, w.stride);
        self.stride = w.stride;
        let safe = name(&self.projected, w, !w.ts.bad[0])?;
        self.solver.add_clause(&[safe]);
        Some(())
    }

    pub(super) fn enumerate(
        &mut self,
        w: &Window,
        target: Lit,
        cones: &mut Vec<Cone>,
        stop: &impl Fn() -> bool,
        cache: &mut Refutations,
        cover: &mut impl FnMut(&[i8], &[Cone], &mut CaseMap, &mut Refutations) -> Option<usize>,
    ) -> Option<usize> {
        extend_cones(w.ts, w.ts.latch.len() % 32, cones);
        self.append(w)?;
        let next = w.at(target, 1);
        let act = self.solver.new_var().lit();
        self.solver
            .add_clause(&[!act, name(&self.projected, w, next)?]);

        // Propagate only the appended gates here. The permanent circuit
        // sees their boundary values after the guard snapshot is restored.
        let mut added = vec![vec![!w.ts.bad[0]], vec![next]];
        for frame in 0..=1 {
            for i in self.initial..w.stride {
                for c in &w.ts.rel[Var::new(i)] {
                    added.push(c.iter().map(|&l| w.at(l, frame)).collect());
                }
            }
        }
        let mut fixed = vec![0; w.stride * 2];
        let Some(roots) = propagate(&added, &mut fixed) else {
            self.solver.add_clause(&[!act]);
            return Some(0);
        };
        let mut seeds = vec![];
        for i in assigned(&fixed) {
            if i % w.stride < self.initial {
                seeds.push(name(&self.original, w, Var::new(i).lit())?.not_if(fixed[i] > 0));
            }
        }
        // The guard list ends in the control registers and an input word.
        // Targets often agree on the next control location. Include only
        // values proved by this target in the key, in stable SAT numbering.
        let row_len = self.guards.len().saturating_sub(32);
        let controls = w.ts.latch.len() % 32;
        let mut location = vec![];
        // After the word and location, the stack pops the row from the end.
        // Move the split halfway toward the shortest safe prefix. When a
        // location is possible, leave more guards than it has bits so even
        // the longest partial key is shorter than a full key with no location.
        let split = row_len - row_len.saturating_sub(controls) / 2;
        if row_len > controls {
            for &g in &self.guards[row_len - controls..row_len] {
                let next = w.at(g, 1);
                let sign = super::value(&fixed, next);
                if sign != 0 {
                    location.push(name(&self.original, w, next)?.not_if(sign > 0));
                }
            }
        }
        // Appending a target moves the second frame. Compute the ranges
        // only after append has advanced the original variable indices.
        let writable = self.units.writable_ranges(fixed.len());
        let mut vals = fixed.clone();
        let mut choices = Vec::with_capacity(self.guards.len() + location.len());
        for cases in 0..256 {
            if stop() {
                return None;
            }
            if !self.solver.solve_limited(&[act], 100_000)? {
                self.solver.add_clause(&[!act]);
                return Some(cases);
            }
            if cases != 0 {
                for range in &writable {
                    vals[range.clone()].copy_from_slice(&fixed[range.clone()]);
                }
            }
            choices.clear();
            let mut block = vec![];
            for (j, &g) in self.guards.iter().enumerate() {
                if j == row_len {
                    // Propagation pops the word first, then the location.
                    // Only actual guard choices belong in the blocking clause.
                    choices.extend_from_slice(&location);
                }
                let x = name(&self.projected, w, g)?;
                let b = self.solver.sat_value(x)?;
                choices.push(name(&self.original, w, g)?.not_if(b));
                block.push(x.not_if(b));
            }
            let mut starts = roots.clone();
            if let Some(entry) = self.snapshots.get(&choices) {
                self.units.restore(entry, &mut vals, &mut starts)?;
            } else {
                let (row, suffix) = choices.split_at(split);
                if !row.is_empty() && !self.snapshots.contains_key(suffix) {
                    let partial = self.units.partial(suffix, &mut vals)?;
                    self.remember(suffix, partial);
                }
                let partial = self.snapshots.get(suffix);
                let rest = if partial.is_some() { row } else { &choices };
                let entry = self.units.snapshot(partial, rest, &mut vals)?;
                // Building the snapshot already applied these assignments.
                starts.extend_from_slice(entry.roots());
                self.remember(&choices, entry);
            }
            self.units.extend(&seeds, &mut vals, &mut starts)?;
            starts.sort_unstable();
            starts.dedup();
            self.map.roots = Some(starts);
            block.truncate(cover(&vals, cones, &mut self.map, cache)?);
            block.push(!act);
            self.solver.add_clause(&block);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transys::Transys;

    fn circuit() -> (Transys, Vec<Lit>, Var, Vec<Lit>) {
        let mut ts = Transys::new();
        let inputs: Vec<_> = (0..33)
            .map(|_| {
                let v = ts.new_var();
                ts.add_input(v);
                v.lit()
            })
            .collect();
        let ctrl = ts.new_var();
        ts.add_latch(ctrl, Some(Lit::FALSE), !inputs[32]);
        let data: Vec<_> = (0..32)
            .map(|i| {
                let d = ts.new_var();
                ts.add_latch(d, Some(Lit::FALSE), inputs[i]);
                d.lit()
            })
            .collect();
        (ts, inputs, ctrl, data)
    }

    #[test]
    fn two_rows_share_only_the_propagated_suffix() {
        let (mut ts, inputs, ctrl, data) = circuit();
        let guards = [data[0], data[1], data[2], data[3], ctrl.lit()];
        // The first guard varies while both rows have the same successor.
        let bad = ts
            .rel
            .new_or(inputs[..32].iter().chain(&guards[1..]).copied());
        ts.bad.push(bad);
        let query = Query::Predecessors {
            target: bad,
            predicates: &guards,
            region: &[],
            input: 0,
        };
        let mut cones = vec![];
        let mut shared = Shared::new(&Window::new(&ts), query, &mut cones).unwrap();
        let target = ts.rel.new_and([ctrl.lit(), !data[4]]);
        let mut seen = vec![];
        let count = shared.enumerate(
            &Window::new(&ts),
            target,
            &mut cones,
            &|| false,
            &mut Refutations::default(),
            &mut |vals, _, _, _| {
                seen.push(super::super::value(vals, data[0]));
                Some(usize::MAX)
            },
        );
        assert_eq!(count, Some(2));
        seen.sort_unstable();
        assert_eq!(seen, [-1, 1]);
        let mut lengths: Vec<_> = shared.snapshots.keys().map(Vec::len).collect();
        lengths.sort_unstable();
        // 32 inputs, one successor control and two guards in the suffix.
        assert_eq!(lengths, [35, 38, 38]);
    }

    #[test]
    fn opposite_successor_controls_split_both_snapshot_keys() {
        let (mut ts, inputs, ctrl, data) = circuit();
        // Only the last input is free. Its negation selects the successor
        // location, independently of the current row and input word.
        let guards = [data[0], ctrl.lit()];
        let bad = ts.rel.new_or(inputs[..32].iter().copied().chain(guards));
        ts.bad.push(bad);
        let query = Query::Predecessors {
            target: bad,
            predicates: &guards,
            region: &[],
            input: 0,
        };
        let mut cones = vec![];
        let mut shared = Shared::new(&Window::new(&ts), query, &mut cones).unwrap();
        for (i, bit) in [true, false, true].into_iter().enumerate() {
            let target = ts.rel.new_and([ctrl.lit().not_if(!bit), !data[i]]);
            let w = Window::new(&ts);
            let mut visits = 0;
            let count = shared.enumerate(
                &w,
                target,
                &mut cones,
                &|| false,
                &mut Refutations::default(),
                &mut |vals, _, map, _| {
                    visits += 1;
                    assert_eq!(
                        super::super::value(vals, inputs[32]),
                        if bit { -1 } else { 1 }
                    );
                    assert!(map.roots.as_ref().unwrap().contains(&idx(inputs[32])));
                    Some(usize::MAX)
                },
            );
            assert_eq!(count, Some(1));
            assert_eq!(visits, 1);
            assert_eq!(shared.snapshots.len(), if i == 0 { 2 } else { 4 });
        }
    }
}
