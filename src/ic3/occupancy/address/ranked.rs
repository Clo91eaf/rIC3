use super::*;

pub(super) struct Ranked {
    pub(super) data: Vec<Vec<Var>>,
    pub(super) before: Vec<Vec<Var>>,
}
impl Layout {
    pub(super) fn ranked(ts: &Transys, root: Var) -> Option<Self> {
        let cone = ts.rel.fanins([root]);
        let latches = |v: Var| {
            ts.rel
                .dep(v)
                .iter()
                .copied()
                .filter(|&x| ts.is_latch(x))
                .collect::<Vec<_>>()
        };
        let logic = |v: Var| {
            ts.rel
                .dep(v)
                .iter()
                .copied()
                .filter(|&x| !ts.rel.is_leaf(x))
                .collect::<Vec<_>>()
        };
        // Collect repeated mux columns. The two halves share selectors
        // across the word. Gate order suggests the relative bit order.
        let mut groups = std::collections::BTreeMap::<_, Vec<_>>::new();
        for (v, _) in ts.rel.iter().skip(1) {
            if !cone.contains(&v) || ts.rel.dep(v).len() != 5 {
                continue;
            }
            let mut word = latches(v);
            let mut selects = logic(v);
            if word.len() != 2 || selects.len() != 3 {
                continue;
            }
            let Some(i) = selects.iter().position(|&g| {
                ts.rel.dep(g).len() == 4 && latches(g).len() == 2 && logic(g).len() == 2
            }) else {
                continue;
            };
            let last = selects.remove(i);
            selects.extend(logic(last));
            word.extend(latches(last));
            groups.entry(selects).or_default().push(word);
        }
        let (selectors, cols) = groups
            .into_iter()
            .find(|(_, cols)| (12..=63).contains(&cols.len()))?;
        let n = cols.len();
        let mut data = vec![];
        let mut active = vec![];
        let mut slots = vec![];
        for (j, &sel) in selectors.iter().enumerate() {
            data.push(cols.iter().rev().map(|row| row[j]).collect::<Vec<_>>());
            let mut terms = vec![];
            let a = ts.rel.dep(sel).iter().copied().find(|&x| {
                terms.clear();
                Self::terms(ts, x.lit(), &mut terms, 0) && terms.len() == 3
            })?;
            slots.push(terms.try_into().ok()?);
            active.push(a);
        }
        // Selector i tests whether another pending slot j precedes it.
        // The diagonal tests a single pending flag.
        let mut before = vec![];
        for (i, &sel) in selectors.iter().enumerate() {
            let mut row = vec![None; selectors.len()];
            for &v in ts.rel.fanins([sel]).iter() {
                if ts.rel.dep(v).len() != 2 {
                    continue;
                }
                let (ls, gs) = (latches(v), logic(v));
                let ([x], [g]) = (ls.as_slice(), gs.as_slice()) else {
                    continue;
                };
                if *g == active[i] {
                    row[i] = Some(*x);
                    continue;
                }
                let d = ts.rel.dep(*g);
                if d.len() == 2 && d.contains(&active[i]) {
                    for (j, y) in active.iter().enumerate() {
                        if j != i && d.contains(y) {
                            row[j] = Some(*x);
                        }
                    }
                }
            }
            before.push(row.into_iter().collect::<Option<Vec<_>>>()?);
        }
        let valid = ts
            .rel
            .dep(root)
            .iter()
            .flat_map(|&v| latches(v))
            .find(|&v| ts.init(v) == Some(Lit::FALSE))?;
        // Look for an adder whose support is a word plus one carry.
        let (back, carry) = ts.rel.iter().skip(1).find_map(|(v, cs)| {
            if !cone.contains(&v) || ts.rel.dep(v).len() != 2 || cs.len() != 4 {
                return None;
            }
            let ls = latches(v);
            let [x] = ls.as_slice() else {
                return None;
            };
            let i = ts.latch.iter().position(|y| y == x)?;
            let run = ts.latch.get(i..=i + n)?;
            let fan = ts.rel.fanins([v]);
            if !run.iter().all(|x| fan.contains(x)) {
                return None;
            }
            let mut rest = ts.latch().filter(|x| fan.contains(x) && !run.contains(x));
            let c = rest.next()?;
            if rest.next().is_some() {
                return None;
            }
            Some((run.iter().rev().copied().collect::<Vec<_>>(), c))
        })?;
        // Each slot receives its shifted address from the same front word.
        let mut candidates: Vec<_> = (0..ts.latch.len().checked_sub(n)?).collect();
        for (i, col) in cols.iter().enumerate() {
            for &x in col {
                let dep = ts.rel.fanins([ts.next(x.lit()).var()]);
                candidates.retain(|&j| dep.contains(&ts.latch[j + i]));
            }
        }
        let start = *candidates.first()?;
        let front: Vec<_> = ts.latch[start..=start + n].iter().rev().copied().collect();
        let mut seen = std::collections::HashSet::new();
        if !front
            .iter()
            .chain(&back)
            .chain(data.iter().flatten())
            .all(|v| seen.insert(*v))
        {
            return None;
        }
        Some(Self {
            observation: Observation::Ranked(Ranked { data, before }),
            front,
            back,
            carry,
            valid,
            slots,
        })
    }
}
