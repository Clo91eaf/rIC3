//! Recognize an ordered pool of split transactions by next-state dependencies.
//! Register order is immaterial. Ambiguous roles abandon this search.
use aig::Aig;
use logicrs::Lit;
use std::collections::{BTreeMap, BTreeSet};

type Set = BTreeSet<usize>;
fn one(mut it: impl Iterator<Item = usize>) -> Option<usize> {
    let first = it.next()?;
    it.next().is_none().then_some(first)
}

pub(super) struct Row {
    pub active: usize,
    pub sent: [usize; 2],
    pub received: [usize; 2],
    pub done: usize,
    pub pending: usize,
    pub dropped: usize,
    pub consumed: usize,
    pub cursor: usize,
    pub older: Vec<usize>,
    pub group: Vec<usize>,
}

pub(super) struct Layout {
    pub rows: Vec<Row>,
    pub count: Vec<usize>,
    pub empty_cursor: usize,
    pub guard: usize,
    pub offset: usize,
    pub carry: usize,
    pub half: usize,
}

struct Graph<'a> {
    aig: &'a Aig,
    latch: Vec<Option<usize>>,
    pairs: BTreeSet<(Lit, Lit)>,
    deps: Vec<Set>,
}

impl Graph<'_> {
    fn reg(&self, l: Lit) -> Option<usize> {
        self.latch[usize::from(l.var())]
    }
    fn support(&self, root: Lit) -> Set {
        let mut result = Set::new();
        let mut todo = vec![root];
        let mut seen = vec![false; self.aig.nodes.len()];
        while let Some(l) = todo.pop() {
            let i = usize::from(l.var());
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            if let Some(r) = self.reg(l) {
                result.insert(r);
            }
            let node = self.aig.nodes[i];
            if node.is_and() {
                todo.extend([node.fanin0, node.fanin1]);
            }
        }
        result
    }

    // Find shared hold terms x & (!occupied & !allocate) in the outer
    // sum of products of register updates. The data bits have other enables.
    fn banks(&self) -> Option<BTreeMap<usize, Set>> {
        let mut holds = BTreeMap::<Lit, Set>::new();
        for (i, r) in self.aig.latchs.iter().enumerate() {
            let mut todo = vec![(r.next, 3)];
            while let Some((l, depth)) = todo.pop() {
                let gate = self.aig.nodes[usize::from(l.var())];
                if gate.is_leaf() {
                    continue;
                }
                let (x, y) = gate.fanin();
                for (bit, en) in [(x, y), (y, x)] {
                    if bit == r.input.lit() && en.polarity() {
                        holds.entry(en).or_default().insert(i + 1);
                    }
                    if depth > 1 {
                        todo.push((bit, depth - 1));
                    }
                }
            }
        }
        let mut banks = BTreeMap::new();
        for (en, bits) in holds {
            if bits.len() < 8 {
                continue;
            }
            let gate = self.aig.nodes[usize::from(en.var())];
            if gate.is_leaf() {
                continue;
            }
            let (x, y) = gate.fanin();
            if x.polarity() || y.polarity() {
                continue;
            }
            if let Some(o) = one([x, y].into_iter().filter_map(|v| self.reg(v)))
                && !bits.contains(&o)
                && banks.insert(o, bits).is_some()
            {
                return None;
            }
        }
        let width = banks.values().next()?.len();
        ((2..=8).contains(&banks.len()) && banks.values().all(|row| row.len() == width))
            .then_some(banks)
    }

    fn joint(&self, i: usize, j: usize, positive: bool, other: bool) -> bool {
        let lit = |k: usize, p: bool| self.aig.latchs[k - 1].input.lit().not_if(!p);
        self.pairs.contains(&(lit(i, positive), lit(j, other)))
    }
    fn row(&self, active: usize, bits: &Set) -> Option<Row> {
        // The two issued bits share their update cone with the pending
        // flag. The two response bits depend on all three. A completion
        // test compares corresponding bits of the two counters.
        let dep = &self.deps;
        let mut classes = BTreeMap::<&Set, Vec<usize>>::new();
        for &i in bits {
            classes.entry(&dep[i]).or_default().push(i);
        }
        let issue = classes.values().find(|v| v.len() == 3)?;
        let response = classes
            .values()
            .filter(|v| v.len() == 2 && issue.iter().all(|i| dep[v[0]].contains(i)))
            .min_by_key(|v| dep[v[0]].len())?;
        let extra = &dep[response[0]] - &dep[issue[0]];
        let done = one(bits
            .intersection(&extra)
            .copied()
            .filter(|i| !response.contains(i)))?;
        let pending = one(issue
            .iter()
            .copied()
            .filter(|&i| self.joint(done, i, true, false)))?;
        let hi = one(issue
            .iter()
            .copied()
            .filter(|&i| self.joint(pending, i, true, true)))?;
        let lo = one(issue.iter().copied().filter(|&i| i != hi && i != pending))?;
        let recv = |bit| {
            one(response
                .iter()
                .copied()
                .filter(|&i| self.joint(bit, i, true, true)))
        };
        let received = [recv(hi)?, recv(lo)?];
        // Both low bits interact with the saved starting offset.
        let offset = one(dep[hi]
            .iter()
            .copied()
            .filter(|&i| self.joint(lo, i, true, true) && self.joint(received[1], i, true, true)))?;
        let dropped = one(bits
            .iter()
            .copied()
            .filter(|&i| dep[i].intersection(bits).count() == 1))?;
        let consumed = one(bits
            .iter()
            .copied()
            .filter(|&i| self.joint(dropped, i, false, false)))?;
        let cursor = one(bits.iter().copied().filter(|&i| {
            self.joint(consumed, i, true, true) && self.joint(consumed, i, false, false)
        }))?;
        Some(Row {
            active,
            sent: [hi, lo],
            received,
            done,
            pending,
            dropped,
            consumed,
            cursor,
            older: vec![],
            group: vec![
                active,
                hi,
                lo,
                received[0],
                received[1],
                done,
                pending,
                dropped,
                consumed,
                offset,
                cursor,
            ],
        })
    }

    fn infer(mut self) -> Option<Layout> {
        let banks = self.banks()?;
        let n = self.aig.latchs.len();
        self.deps.push(Set::new());
        let mut total = 0;
        for r in &self.aig.latchs {
            let support = self.support(r.next);
            total += support.len();
            if total > 1_000_000 {
                return None;
            }
            self.deps.push(support);
        }
        for node in self.aig.nodes.iter().filter(|g| g.is_and()) {
            let (x, y) = node.fanin();
            if self.reg(x).is_some() && self.reg(y).is_some() {
                self.pairs.insert((x, y));
                self.pairs.insert((y, x));
            }
        }
        let dep = &self.deps;
        let mut rows: Vec<_> = banks
            .iter()
            .map(|(&active, bits)| self.row(active, bits))
            .collect::<Option<_>>()?;
        let done: Vec<_> = rows.iter().map(|r| r.done).collect();
        // Removing row-specific age bits leaves exactly the common inputs
        // to the total counter. Each carry stage adds its own state bit.
        let mut common = dep[rows[0].sent[0]].clone();
        for r in &rows {
            common.retain(|x| dep[r.sent[0]].contains(x));
        }
        let mut order = Set::new();
        for r in &mut rows {
            let diff = &dep[r.sent[0]] - &common;
            for k in &done {
                let older = one(diff.iter().copied().filter(|&i| dep[i].contains(k)))?;
                if !banks[&r.active].contains(&older) || !order.insert(older) {
                    return None;
                }
                r.older.push(older);
            }
            let used = &dep[r.consumed] | &dep[r.sent[0]];
            let mut more: Vec<_> = banks[&r.active]
                .intersection(&used)
                .copied()
                .filter(|i| !r.older.contains(i) && !r.group.contains(i))
                .collect();
            // Order auxiliary status fields by cone size. Distinguish two
            // otherwise symmetric data-valid bits by their read position.
            more.sort_by_key(|&i| (dep[i].len(), self.joint(r.cursor, i, true, true)));
            r.group.extend(more);
        }
        let mut count = vec![];
        while count.len() < 64
            && let Some(bit) = one((1..=n).filter(|i| {
                dep[*i].len() == common.len() + 1
                    && dep[*i].contains(i)
                    && !common.contains(i)
                    && common.is_subset(&dep[*i])
            }))
        {
            count.push(bit);
            common.insert(bit);
        }
        if (1u128 << count.len()) <= (rows.len() * 2) as u128 {
            return None;
        }
        let r = &rows[0];
        let read = &dep[r.consumed];
        let empty_cursor = one(dep[r.cursor].difference(read).copied())?;
        let mut observed = Set::new();
        for i in self.support(self.aig.bads[0]) {
            observed.extend(&dep[i]);
        }
        let guard = one(observed.difference(read).copied().filter(|&i| {
            dep[i].contains(&i)
                && order.is_subset(&dep[i])
                && dep[i].iter().all(|j| *j == i || read.contains(j))
        }))?;
        let feedback: Vec<_> = read
            .iter()
            .copied()
            .filter(|&i| dep[i] == *read && !rows.iter().any(|r| r.consumed == i))
            .collect();
        // The shared read position is the parity of the starting offset
        // and the carry. Only the carry is reset to zero.
        let carry = one(feedback
            .iter()
            .copied()
            .filter(|&i| self.aig.latchs[i - 1].init == Some(Lit::FALSE)))?;
        let parity =
            |&i: &usize| self.joint(carry, i, true, false) && self.joint(carry, i, false, true);
        let offset = one(feedback
            .iter()
            .filter(|i| parity(i))
            .copied()
            .filter(|&i| !self.joint(carry, i, true, true)))?;
        let half = one(feedback
            .iter()
            .filter(|i| parity(i))
            .copied()
            .filter(|&i| self.joint(carry, i, true, true)))?;
        Some(Layout {
            rows,
            count,
            empty_cursor,
            guard,
            offset,
            carry,
            half,
        })
    }
}

pub(super) fn recognize(aig: &Aig) -> Option<Layout> {
    let mut latch = vec![None; aig.nodes.len()];
    for (j, r) in aig.latchs.iter().enumerate() {
        latch[usize::from(r.input)] = Some(j + 1);
    }
    Graph {
        aig,
        latch,
        pairs: BTreeSet::new(),
        deps: vec![],
    }
    .infer()
}
