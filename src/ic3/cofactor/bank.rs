//! Track predicates on stored words. A state consists of the address
//! registers, the remaining control flags and a set of banks known to
//! satisfy the predicate. An absent bit imposes no restriction.
use super::{Builder, assign, functional, gates, get};
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use giputils::hash::{GHashMap, GHashSet};
use logicrs::{DagCnf, Lit, LitVec, Var, satif::Satif};
use std::collections::{BTreeMap, VecDeque};

struct Layout {
    address: Vec<Var>,
    controls: Vec<Var>,
    flags: Vec<Var>,
    data: Vec<Var>,
    words: Vec<Vec<Var>>,
}

impl Layout {
    // Guess a bank from bits sharing address dependencies, then align
    // words by the input bit that can be written at multiple addresses.
    // Every use of the guessed correspondence is checked below.
    fn discover(ts: &Transys, stop: &impl Fn() -> bool) -> Option<Self> {
        let mut groups = BTreeMap::<Vec<Var>, Vec<Var>>::new();
        let mut drivers = GHashMap::new();
        for v in ts.latch() {
            if stop() {
                return None;
            }
            let cone = ts.rel.fanins([ts.next(v.lit()).var()]);
            let address: Vec<_> = ts
                .latch()
                .filter(|&x| x != v && cone.contains(&x))
                .collect();
            if !(1..=10).contains(&address.len()) {
                continue;
            }
            let inputs: Vec<_> = ts.input().filter(|x| cone.contains(x)).collect();
            if inputs.len() <= 12 {
                groups.entry(address).or_default().push(v);
                drivers.insert(v, inputs);
            }
        }
        let (address, bank) = groups.into_iter().max_by_key(|(_, b)| b.len())?;
        let flags: Vec<_> = ts
            .latch()
            .filter(|v| !address.contains(v) && !bank.contains(v))
            .collect();
        if flags.len() > 5
            || bank.len() < ts.latch.len() / 2
            || address.iter().any(|v| bank.contains(v))
        {
            return None;
        }
        let mut columns = BTreeMap::<Var, Vec<Var>>::new();
        for v in &bank {
            for &x in &drivers[v] {
                columns.entry(x).or_default().push(*v);
            }
        }
        let selectors = ts
            .rel
            .fanins(address.iter().map(|&v| ts.next(v.lit()).var()));
        let controls: Vec<_> = ts
            .input()
            .filter(|v| {
                selectors.contains(v) || columns.get(v).is_some_and(|col| col.len() == bank.len())
            })
            .collect();
        if controls.len() > 5 || controls.len() + address.len() > 12 {
            return None;
        }
        columns.retain(|v, col| !controls.contains(v) && col.len() > 1);
        let width = columns.len();
        let count = columns.values().next()?.len();
        if !(2..=16).contains(&count) || width < 2 || width * count != bank.len() {
            return None;
        }
        let mut words = vec![Vec::new(); count];
        let mut data = vec![];
        let mut seen = GHashSet::new();
        for (v, col) in columns {
            if col.len() != count {
                return None;
            }
            data.push(v);
            for (w, x) in words.iter_mut().zip(col) {
                if !seen.insert(x) {
                    return None;
                }
                w.push(x);
            }
        }
        Some(Self {
            address,
            controls,
            flags,
            data,
            words,
        })
    }

    fn predicate(&self, ts: &Transys) -> Option<Var> {
        // Look for a gate depending on the complete input word alone.
        let mut pure: GHashSet<_> = self.data.iter().copied().collect();
        for (v, c) in ts.rel.iter().skip(1) {
            if !c.is_empty() && ts.rel.dep(v).iter().all(|d| pure.contains(d)) {
                pure.insert(v);
            }
        }
        let cone = ts
            .rel
            .fanins(self.flags.iter().map(|&v| ts.next(v.lit()).var()));
        for v in ts
            .rel
            .var_iter_woc()
            .filter(|v| pure.contains(v) && cone.contains(v))
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .take(32)
        {
            let deps = ts.rel.fanins([v]);
            if self.data.iter().all(|x| deps.contains(x)) {
                return Some(v);
            }
        }
        None
    }

    fn initial(&self, ts: &Transys) -> Option<usize> {
        let mut value = 0;
        for (i, &v) in self.address.iter().chain(&self.flags).enumerate() {
            if ts.init(v)?.try_constant()? {
                value |= 1 << i
            }
        }
        Some(value)
    }
}

struct Edge {
    address: usize,
    hold: usize,
    write: usize,
    flags: Vec<Lit>,
    bad: Lit,
}

impl Layout {
    fn edge(&self, ts: &Transys, m: &[Lit]) -> Option<Edge> {
        let nx = |v: Var| get(m, ts.next(v.lit()));
        let mut address = 0;
        for (i, &v) in self.address.iter().enumerate() {
            if nx(v).try_constant()? {
                address |= 1 << i;
            }
        }
        let mut hold = 0;
        let mut write = 0;
        for (i, word) in self.words.iter().enumerate() {
            if word.iter().all(|&v| nx(v) == v.lit()) {
                hold |= 1 << i;
            }
            if word.iter().zip(&self.data).all(|(&v, &x)| nx(v) == x.lit()) {
                write |= 1 << i;
            }
            // Other updates, including reset data, forget the predicate.
        }
        Some(Edge {
            address,
            hold,
            write,
            flags: self.flags.iter().copied().map(nx).collect(),
            bad: get(m, ts.bad[0]),
        })
    }
}

#[derive(Default)]
struct Abstract {
    solver: cadical::CaDiCaL,
    loaded: GHashSet<Var>,
    images: GHashMap<(usize, usize, Vec<Lit>, Lit, Option<bool>), Vec<usize>>,
}

impl Abstract {
    // Stop expanding after a few layers. This is an overapproximation:
    // every concrete transition satisfies all clauses retained so far.
    fn load(&mut self, rel: &DagCnf, edge: &Edge, labels: &[Lit]) {
        self.solver.new_var_to(rel.max_var());
        let mut todo: Vec<_> = edge
            .flags
            .iter()
            .chain(labels)
            .chain([&edge.bad])
            .map(|l| l.var())
            .collect();
        for _ in 0..10 {
            let mut q = vec![];
            for v in todo {
                if !self.loaded.insert(v) {
                    continue;
                }
                for c in &rel[v] {
                    self.solver.add_clause(c);
                }
                q.extend_from_slice(rel.dep(v));
            }
            todo = q;
            if todo.is_empty() {
                break;
            }
        }
    }

    fn successors(
        &mut self,
        layout: &Layout,
        edge: &Edge,
        labels: &[Lit],
        flags: usize,
        mask: usize,
        input: Option<bool>,
    ) -> Option<&[usize]> {
        let key = (flags, mask, edge.flags.clone(), edge.bad, input);
        if !self.images.contains_key(&key) {
            let mut a: Vec<_> = layout
                .flags
                .iter()
                .enumerate()
                .map(|(i, v)| v.lit().not_if(flags >> i & 1 == 0))
                .collect();
            for (i, &l) in labels[..layout.words.len()].iter().enumerate() {
                if mask >> i & 1 != 0 {
                    a.push(l);
                }
            }
            if let Some(value) = input {
                a.push(labels.last()?.not_if(!value));
            }
            a.push(edge.bad);
            if self.solver.solve_limited(&a, 1000) != Some(false) {
                return None;
            }
            a.pop();
            let start = a.len();
            let mut image = vec![];
            for x in 0..1 << edge.flags.len() {
                a.truncate(start);
                for (i, &l) in edge.flags.iter().enumerate() {
                    a.push(l.not_if(x >> i & 1 == 0));
                }
                if self.solver.solve_limited(&a, 120) != Some(false) {
                    image.push(x);
                }
            }
            self.images.insert(key.clone(), image);
        }
        Some(&self.images[&key])
    }
}

pub(super) fn prove(ts: &Transys, stop: impl Fn() -> bool) -> Option<BlProof> {
    if ts.input.len() < ts.latch.len()
        || !ts.constraint.is_empty()
        || ts.bad.len() != 1
        || ts.init.len() != ts.latch.len()
        || ts.latch.len() > 2048
        || !functional(ts)
    {
        return None;
    }
    let layout = Layout::discover(ts, &stop)?;
    let initial = layout.initial(ts)?;
    let pred = layout.predicate(ts)?;
    let mut builder = Builder::default();
    let mut rel = ts.rel.clone();
    let mut map: Vec<_> = ts.rel.var_iter().map(|v| v.lit()).collect();
    let mut labels = vec![];
    let slice = gates(&ts.rel, &ts.rel.fanins([pred]));
    for word in layout.words.iter().chain([&layout.data]) {
        for (&v, &x) in layout.data.iter().zip(word) {
            map[usize::from(v)] = x.lit();
        }
        builder.eval(&ts.rel, &mut rel, &mut map, &slice)?;
        labels.push(map[usize::from(pred)]);
    }
    let mut proof = ts.clone();
    proof.rel = rel.clone();
    let all: Vec<_> = ts
        .rel
        .iter()
        .skip(1)
        .filter_map(|(v, c)| (!c.is_empty()).then_some(v))
        .collect();
    let bits = layout.address.len();
    let mut states = vec![None; 1 << (bits + layout.flags.len())];
    states[initial] = Some(0usize);
    let mut queue = VecDeque::from([initial]);
    let mut edges = GHashMap::new();
    let mut abs = Abstract::default();
    abs.solver.new_var_to(Var::CONST);
    abs.solver.add_clause(&[Lit::TRUE]);
    let mut budget = 32_000_000usize;
    while let Some(s) = queue.pop_front() {
        let mask = states[s]?;
        let addr = s & ((1 << bits) - 1);
        for u in 0..1 << layout.controls.len() {
            if stop() {
                return None;
            }
            if !edges.contains_key(&(addr, u)) {
                budget = budget.checked_sub(all.len())?;
                assign(&mut map, &layout.address, addr);
                assign(&mut map, &layout.controls, u);
                builder.eval(&ts.rel, &mut rel, &mut map, &all)?;
                let edge = layout.edge(ts, &map)?;
                abs.load(&rel, &edge, &labels);
                edges.insert((addr, u), edge);
            }
            let edge = &edges[&(addr, u)];
            for input in if edge.write == 0 {
                &[None][..]
            } else {
                &[Some(false), Some(true)][..]
            } {
                let successors = abs.successors(&layout, edge, &labels, s >> bits, mask, *input)?;
                let target = (mask & edge.hold) | if *input == Some(true) { edge.write } else { 0 };
                for &z in successors {
                    let idx = edge.address | (z << bits);
                    // A join retains only facts true on every incoming path.
                    let merged = states[idx].unwrap_or(target) & target;
                    if states[idx] != Some(merged) {
                        states[idx] = Some(merged);
                        queue.push_back(idx);
                    }
                }
            }
        }
    }
    let mut cases = vec![];
    for (s, mask) in states.into_iter().enumerate() {
        let Some(mask) = mask else { continue };
        let control = layout
            .address
            .iter()
            .chain(&layout.flags)
            .enumerate()
            .map(|(i, v)| v.lit().not_if(s >> i & 1 == 0));
        let facts = labels
            .iter()
            .enumerate()
            .filter_map(|(i, &l)| (mask >> i & 1 != 0).then_some(l));
        cases.push(proof.rel.new_and(control.chain(facts)));
    }
    log::info!(
        "IC3 closed {} control states over {} stored words",
        cases.len(),
        layout.words.len()
    );
    proof.bad = LitVec::from(!proof.rel.new_or(cases));
    Some(BlProof::new(proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transys::unroll::TransysUnroll;

    // Alternate writes between two slots. A flag records whether the
    // previous write had both bits set. Other stored words are arbitrary.
    fn buffer(corrupt: bool) -> Transys {
        let mut ts = Transys::new();
        for _ in 0..6 {
            let i = ts.new_var();
            ts.add_input(i);
        }
        let payload = [ts.input[0].lit(), ts.input[1].lit()];
        let enable = ts.input[2].lit();
        let addr = ts.new_var();
        let flag = ts.new_var();
        let mut good = vec![];
        for j in 0..2 {
            let selected = ts.rel.new_and([enable, addr.lit().not_if(j == 0)]);
            let mut word = vec![];
            for (i, &bit) in payload.iter().enumerate() {
                let q = ts.new_var();
                let src = bit.not_if(corrupt && j == 1 && i == 1);
                let next = ts.rel.new_ite(selected, src, q.lit());
                ts.add_latch(q, Some(Lit::FALSE), next);
                word.push(q.lit());
            }
            good.push(ts.rel.new_and(word));
        }
        let next = ts.rel.new_ite(enable, !addr.lit(), addr.lit());
        ts.add_latch(addr, Some(Lit::FALSE), next);
        let value = ts.rel.new_and(payload);
        let next = ts.rel.new_ite(enable, value, flag.lit());
        ts.add_latch(flag, Some(Lit::FALSE), next);
        let last = ts.rel.new_ite(addr.lit(), good[0], good[1]);
        ts.bad.push(ts.rel.new_and([flag.lit(), !last]));
        ts
    }

    #[test]
    fn checked_word_certificate_is_inductive_and_safe() {
        let ts = buffer(false);
        assert!(prove(&ts, || true).is_none());
        let proof = prove(&ts, || false).unwrap();
        let mut u = TransysUnroll::new(&proof.proof);
        u.unroll_to(1);
        let mut solver = cadical::CaDiCaL::new();
        for k in 0..=1 {
            u.load_trans(&mut solver, k, true);
        }
        let bad = proof.bad[0];
        assert!(!solver.solve(&[!bad, ts.bad[0]]));
        assert!(!solver.solve(&[!bad, u.lit_next(bad, 1)]));
        proof.load_init(&mut solver);
        assert!(!solver.solve(&[bad]));
    }

    #[test]
    fn one_changed_bit_invalidates_the_word_predicate() {
        let ts = buffer(true);
        assert!(Layout::discover(&ts, &|| false).is_some());
        assert!(prove(&ts, || false).is_none());
    }
}
