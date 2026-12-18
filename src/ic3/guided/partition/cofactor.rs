//! Share refutations across branches that leave the same Boolean function.
//! A branch fixes many selectors. Substitute them, keeping arithmetic on
//! current-state words opaque until the SAT query needs it. Only identical
//! residual functions share a symbol. Never reuse a branch's assignments.
use super::{CaDiCaL, CaseMap, Cone, Lit, Satif, Var, Window, idx, value};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub(super) struct Cofactors {
    // Each new target can change Window::stride. Reserve fixed namespaces
    // for the two frames and the interned nodes throughout this search.
    frame: usize,
    unique: HashMap<Vec<Lit>, Lit>,
    nodes: Vec<Vec<Lit>>,
    cores: Vec<Vec<Lit>>,
    functional: Vec<Option<bool>>,
    memo: Vec<Option<Lit>>,
    touched: Vec<usize>,
}

impl Cofactors {
    pub(super) fn new(stride: usize) -> Self {
        Self {
            frame: (stride + 256).next_power_of_two(),
            ..Self::default()
        }
    }

    fn and(&mut self, mut args: Vec<Lit>) -> Option<Lit> {
        if args.contains(&Lit::FALSE) {
            return Some(Lit::FALSE);
        }
        args.retain(|&l| l != Lit::TRUE);
        args.sort_unstable();
        args.dedup();
        if conflicting(&args) {
            return Some(Lit::FALSE);
        }
        match args.as_slice() {
            [] => Some(Lit::TRUE),
            [x] => Some(*x),
            _ => {
                if let Some(&lit) = self.unique.get(&args) {
                    return Some(lit);
                }
                if self.nodes.len() >= 1 << 20 {
                    return None;
                }
                let lit = Var::new(self.size()).lit();
                self.nodes.push(args.clone());
                self.unique.insert(args, lit);
                Some(lit)
            }
        }
    }

    pub(super) fn size(&self) -> usize {
        (2 * self.frame) + self.nodes.len()
    }

    // Interned conjunctions are numbered after both frames and all their
    // arguments. Original signals are opaque to the folded circuit.
    pub(super) fn conjunction(&self, i: usize) -> Option<&[Lit]> {
        Some(&self.nodes[i.checked_sub(2 * self.frame)?])
    }

    // Partition demands without opening the arithmetic. All outputs of a
    // word share one key. Walk interned conjunctions only once, joining
    // demands that reach the same gate or free input in either frame.
    pub(super) fn components(&self, roots: &[Lit], groups: &[Cone]) -> Option<Vec<Vec<Lit>>> {
        fn find(parent: &mut [usize], mut i: usize) -> usize {
            while i != parent[i] {
                parent[i] = parent[parent[i]];
                i = parent[i];
            }
            i
        }
        let mut parent: Vec<_> = (0..roots.len()).collect();
        let mut seen = HashMap::new();
        let mut stack = vec![];
        let mut costs = Vec::with_capacity(roots.len());
        for (j, &root) in roots.iter().enumerate() {
            let mut depth = 0;
            let start = seen.len();
            stack.push(root);
            while let Some(l) = stack.pop() {
                let i = idx(l);
                if i == 0 {
                    continue;
                }
                let g = groups.get(i).copied().unwrap_or_default();
                depth = depth.max(g.depth);
                let key = if g.word == 0 { (0, i) } else { (g.word, 0) };
                if let Some(&other) = seen.get(&key) {
                    let a = find(&mut parent, j);
                    parent[a] = find(&mut parent, other);
                } else {
                    seen.insert(key, j);
                    if let Some(args) = self.conjunction(i) {
                        stack.extend_from_slice(args);
                    }
                }
            }
            costs.push((depth, seen.len() - start));
        }
        let mut parts = std::collections::BTreeMap::new();
        for (j, (&l, (depth, size))) in roots.iter().zip(costs).enumerate() {
            let (d, n, xs) = parts.entry(find(&mut parent, j)).or_insert((0, 0, vec![]));
            *d = (*d).max(depth);
            *n += size;
            xs.push(l);
        }
        // A single deep component already benefits from lazy word expansion.
        if parts.values().filter(|(d, _, _)| *d != 0).count() < 2 {
            return None;
        }
        let mut parts: Vec<_> = parts.into_values().collect();
        parts.sort_by_key(|(d, n, _)| (*d, *n));
        Some(parts.into_iter().map(|(_, _, xs)| xs).collect())
    }

    pub(super) fn excludes(&self, roots: &[Lit]) -> bool {
        roots.contains(&Lit::FALSE)
            || conflicting(roots)
            || self
                .cores
                .iter()
                .any(|core| core.iter().all(|l| roots.binary_search(l).is_ok()))
    }

    pub(super) fn record(&mut self, solver: &CaDiCaL, roots: &[Lit], assumptions: &[Lit]) {
        if self.cores.len() >= 4096 {
            return;
        }
        let core: Vec<_> = assumptions
            .iter()
            .zip(roots)
            .filter_map(|(&a, &r)| solver.unsat_has(a).then_some(r))
            .collect();
        if !core.is_empty() && core.len() <= 512 {
            self.cores.push(core);
        }
    }

    // A positive conjunction is a collection of demands. Splitting it
    // lets a conflict mention only the conjuncts it actually used.
    fn demand(&self, roots: &mut Vec<Lit>, seen: &mut HashSet<Lit>, l: Lit) {
        if l.polarity() && idx(l) >= (2 * self.frame) {
            if !seen.insert(l) {
                return;
            }
            for &x in &self.nodes[idx(l) - (2 * self.frame)] {
                self.demand(roots, seen, x);
            }
        } else if l != Lit::TRUE {
            roots.push(l);
        }
    }

    fn clear_memo(&mut self, size: usize) {
        for i in self.touched.drain(..) {
            self.memo[i] = None;
        }
        self.memo.resize(size, None);
    }

    // The demands !(a & b) and !(!a & !b) together imply a = !b.
    // Substitute a free leaf once, simultaneously in all demands. In
    // particular, never recursively chase equalities around a cycle.
    // Every original model satisfies the result. A model of the result
    // alone need not satisfy the original demands.
    pub(super) fn substitute_inputs(
        &mut self,
        w: &Window,
        groups: &[Cone],
        roots: &[Lit],
    ) -> Option<Vec<Lit>> {
        let cut = 2 * self.frame;
        // Reuse the folding workspace. The first stride stores leaf
        // replacements, followed by the images of existing conjunctions.
        self.clear_memo((w.stride + self.nodes.len()).max(2 * w.stride));
        for &l in roots {
            if l.polarity() || idx(l) < cut {
                continue;
            }
            let &[a, b] = self.nodes[idx(l) - cut].as_slice() else {
                continue;
            };
            let i = idx(a);
            if i < w.stride
                && groups.get(i)?.word == 0
                && w.ts.rel[a.var()].is_empty()
                && self.memo[i].is_none()
                && self
                    .unique
                    .get(&[!a, !b][..])
                    .is_some_and(|x| roots.binary_search(&!*x).is_ok())
            {
                self.memo[i] = Some(b.not_if(a.polarity()));
                self.touched.push(i);
            }
        }
        if self.touched.is_empty() {
            return None;
        }
        let mut reduced = vec![];
        let mut seen = HashSet::new();
        for &l in roots {
            let x = self.substitute(w.stride, l, 0)?;
            self.demand(&mut reduced, &mut seen, x);
        }
        reduced.sort_unstable();
        reduced.dedup();
        (reduced != roots).then_some(reduced)
    }

    fn substitute(&mut self, stride: usize, l: Lit, depth: usize) -> Option<Lit> {
        if depth > 512 || (cfg!(debug_assertions) && depth > 128) {
            return None;
        }
        let i = idx(l);
        if i < stride {
            return Some(self.memo[i].map_or(l, |x| x.not_if(!l.polarity())));
        }
        let Some(node) = i.checked_sub(2 * self.frame) else {
            return Some(l);
        };
        let slot = stride + node;
        if let Some(x) = self.memo[slot] {
            return Some(x.not_if(!l.polarity()));
        }
        let mut args = self.nodes[node].clone();
        for x in &mut args {
            *x = self.substitute(stride, *x, depth + 1)?;
        }
        let x = self.and(args)?;
        self.memo[slot] = Some(x);
        self.touched.push(slot);
        Some(x.not_if(!l.polarity()))
    }

    pub(super) fn roots(
        &mut self,
        w: &Window,
        vals: &[i8],
        groups: &[Cone],
        starts: &[usize],
    ) -> Option<Vec<Lit>> {
        if w.stride > self.frame || vals.len() != 2 * w.stride {
            return None;
        }
        self.clear_memo(vals.len());
        self.functional.resize(w.stride, None);
        let mut fold = Fold {
            w,
            vals,
            groups,
            cache: self,
        };
        let mut roots = vec![];
        let mut seen = HashSet::new();
        for &i in starts {
            if i == 0 {
                continue;
            }
            if fold.word(i) {
                roots.push(Var::new(i).lit().not_if(vals[i] < 0));
                continue;
            }
            // The output is fixed. Demand every remaining gate clause,
            // including those that force an input rather than the output.
            for c in &w.ts.rel[Var::new(i % w.stride)] {
                let l = fold.clause(c, i / w.stride, 0)?;
                fold.cache.demand(&mut roots, &mut seen, l);
            }
        }
        roots.sort_unstable();
        roots.dedup();
        Some(roots)
    }

    // Frame-one leaves are free inputs. The remaining original symbols
    // refer to frame-zero word cones, with all their original clauses.
    pub(super) fn expand(
        &self,
        i: usize,
        w: &Window,
        map: &mut CaseMap,
        solver: &mut CaDiCaL,
        stack: &mut Vec<usize>,
        clause: &mut Vec<Lit>,
    ) {
        if i >= (2 * self.frame) {
            let out = map.vars[i].lit();
            clause.clear();
            clause.push(out);
            for &l in &self.nodes[i - (2 * self.frame)] {
                let a = map.symbol(l, solver, stack);
                solver.add_clause(&[!out, a]);
                clause.push(!a);
            }
            solver.add_clause(clause);
        } else if i < self.frame {
            for c in &w.ts.rel[Var::new(i)] {
                clause.clear();
                clause.extend(c.iter().map(|&l| map.symbol(l, solver, stack)));
                solver.add_clause(clause);
            }
        }
    }
}

fn conflicting(sorted: &[Lit]) -> bool {
    sorted.windows(2).any(|p| p[0] == !p[1])
}

impl CaseMap {
    pub(super) fn symbol(&mut self, l: Lit, solver: &mut CaDiCaL, stack: &mut Vec<usize>) -> Lit {
        let i = idx(l);
        if i != 0 && self.vars[i].is_constant() {
            self.bind(i, solver.new_var());
            stack.push(i);
        }
        self.vars[i].lit().not_if(!l.polarity())
    }
}

struct Fold<'a, 't> {
    w: &'a Window<'t>,
    vals: &'a [i8],
    groups: &'a [Cone],
    cache: &'a mut Cofactors,
}

impl Fold<'_, '_> {
    fn word(&self, i: usize) -> bool {
        self.groups.get(i).is_some_and(|g| g.word != 0)
    }

    fn clause(&mut self, c: &[Lit], frame: usize, depth: usize) -> Option<Lit> {
        if c.iter().any(|&x| value(self.vals, self.w.at(x, frame)) > 0) {
            return Some(Lit::TRUE);
        }
        let mut args = vec![];
        for &x in c {
            match self.expr(self.w.at(x, frame), depth)? {
                Lit::TRUE => return Some(Lit::TRUE),
                Lit::FALSE => (),
                z => args.push(!z),
            }
        }
        Some(!self.cache.and(args)?)
    }

    fn expr(&mut self, l: Lit, depth: usize) -> Option<Lit> {
        if depth > 512 || (cfg!(debug_assertions) && depth > 128) {
            return None;
        }
        let i = idx(l);
        if self.vals[i] != 0 {
            return Some(Lit::constant(value(self.vals, l) > 0));
        }
        if let Some(y) = self.cache.memo[i] {
            return Some(y.not_if(!l.polarity()));
        }
        let j = i % self.w.stride;
        let t = i / self.w.stride;
        let v = Var::new(j);
        let clauses = &self.w.ts.rel[v];
        if clauses.is_empty() || self.word(i) {
            return Some(
                Var::new(t * self.cache.frame + j)
                    .lit()
                    .not_if(!l.polarity()),
            );
        }
        if !*self.cache.functional[j].get_or_insert_with(|| determined(self.w, v)) {
            return None;
        }
        // For a determined gate, its output is true iff some clause
        // with a positive output has all its other literals false.
        let mut neg = vec![];
        for c in clauses {
            let (&out, other) = c.split_last()?;
            if out.polarity() {
                neg.push(self.clause(other, t, depth + 1)?);
            }
        }
        let y = !self.cache.and(neg)?;
        self.cache.memo[i] = Some(y);
        self.cache.touched.push(i);
        Some(y.not_if(!l.polarity()))
    }
}

// Some DAG relations have only one implication. Substituting their
// positive clauses as a function would strengthen the query. Check that
// every fan-in assignment forces at least one output polarity. For wide
// gates recognize the dual clauses of an AND or OR.
fn determined(w: &Window, v: Var) -> bool {
    let rel = &w.ts.rel;
    let deps = rel.dep(v);
    let clauses = &rel[v];
    if clauses
        .iter()
        .any(|c| c.split_last().unwrap().1.iter().any(|x| x.var() == v))
    {
        return false;
    }
    if deps.len() > 6 {
        return clauses.iter().any(|c| {
            let (&out, args) = c.split_last().unwrap();
            args.iter()
                .all(|&a| clauses.iter().any(|d| d.as_slice() == [!a, !out]))
        });
    }
    let mut covered = 0u64;
    for c in clauses {
        let mut forced = u64::MAX;
        for &x in c.split_last().unwrap().1 {
            let bits = if x.var().is_constant() {
                0
            } else {
                let Some(k) = deps.iter().position(|&d| d == x.var()) else {
                    return false;
                };
                [
                    0xaaaa_aaaa_aaaa_aaaa,
                    0xcccc_cccc_cccc_cccc,
                    0xf0f0_f0f0_f0f0_f0f0,
                    0xff00_ff00_ff00_ff00,
                    0xffff_0000_ffff_0000,
                    0xffff_ffff_0000_0000,
                ][k]
            };
            forced &= if x.polarity() { !bits } else { bits };
        }
        covered |= forced;
    }
    covered == u64::MAX
}

#[cfg(test)]
mod tests {
    use super::super::{Transys, set};
    use super::*;
    use crate::transys::TransysIf;

    #[test]
    fn component_keys_join_outputs_of_one_word_and_shared_inputs() {
        let mut c = Cofactors::new(8);
        let mut groups = vec![Cone::default(); 8];
        let [x, y, a, b, z] = [1, 2, 3, 4, 5].map(|i| Var::new(i).lit());
        for (v, word) in [(x, 1), (y, 1), (z, 2)] {
            groups[idx(v)].word = word;
            groups[idx(v)].depth = word as u32;
        }
        let left = c.and(vec![x, a]).unwrap();
        let right = c.and(vec![z, b]).unwrap();
        let bridge = c.and(vec![a, b]).unwrap();
        let parts = c.components(&[!y, left, !right], &groups).unwrap();
        assert_eq!(parts, [vec![!y, left], vec![!right]]);
        assert!(c.components(&[left, !right, !bridge], &groups).is_none());
        let next_a = Var::new(c.frame + idx(a)).lit();
        let separate = c.and(vec![next_a, z]).unwrap();
        assert!(c.components(&[left, separate], &groups).is_some());
    }

    #[test]
    fn satisfied_components_still_require_the_original_sample_query() {
        use super::super::{Case, Refutations};
        let mut ts = Transys::new();
        let [a, b] = [(); 2].map(|_| {
            let input = ts.new_var();
            ts.add_input(input);
            input.lit()
        });
        let equal = !ts.rel.new_xor(a, b);
        let [x, y] = [(); 2].map(|_| {
            let bits = [(); 32].map(|_| {
                let v = ts.new_var();
                ts.add_latch(v, None, v.lit());
                v.lit()
            });
            (0..82).fold(bits[0], |out, _| ts.rel.new_xor(out, bits[1]))
        });
        let w = Window::new(&ts);
        let mut groups = vec![];
        super::super::extend_cones(&ts, 0, &mut groups);
        let mut vals = vec![0; 2 * w.stride];
        for l in [Lit::TRUE, equal, x, y] {
            set(&mut vals, l);
        }
        let mut cache = Refutations {
            shared: true,
            cofactors: Some(Cofactors::new(w.stride)),
            ..Default::default()
        };
        let mut map = CaseMap::default();
        let mut query = |sample: Option<&[Vec<Lit>]>| {
            w.check_case(&vals, &groups, &mut map, sample, Some(&mut cache), &|| {
                false
            })
        };
        assert!(matches!(query(None), Some(Case::Possible(c)) if c.is_empty()));
        let low = !ts.latch[0].lit();
        assert!(matches!(query(Some(&[vec![low]])), Some(Case::Possible(c)) if c == [vec![low]]));
        assert!(cache.satisfied.len() >= 2);

        // A previously feasible word is now contradictory. Its sibling
        // still matches the cache, but cannot justify skipping this check.
        set(&mut vals, low);
        assert!(matches!(
            w.check_case(&vals, &groups, &mut map, None, Some(&mut cache), &|| false),
            Some(Case::Excluded)
        ));
    }

    #[test]
    fn packed_conflicts_must_cover_every_lane_and_keep_words_independent() {
        use super::super::{extend_cones, table::Tables};
        let mut ts = Transys::new();
        let words = [(); 2].map(|_| {
            let bits = [(); 32].map(|_| {
                let v = ts.new_var();
                ts.add_latch(v, None, v.lit());
                v.lit()
            });
            let parity = bits[23..]
                .iter()
                .fold(bits[0], |x, &y| ts.rel.new_xor(x, y));
            (bits, parity)
        });
        let [(xs, x), (ys, y)] = words;
        // Expose both parities at a word boundary.
        ts.rel.new_and([x, y]);
        let u = ts.new_var().lit();
        let v = ts.new_var().lit();
        let mut groups = vec![];
        extend_cones(&ts, 0, &mut groups);
        let w = Window::new(&ts);
        let mut c = Cofactors::new(w.stride);
        let mut tables = Tables::default();
        let mut map = CaseMap::default();
        // The first two clauses force u in complementary sets of lanes.
        // The third forces !u when v is asserted.
        let terms = [
            !c.and(vec![x, !u]).unwrap(),
            !c.and(vec![!x, !u]).unwrap(),
            !c.and(vec![u, v]).unwrap(),
            v,
        ];
        for mask in 0..16 {
            let mut roots = xs[..23].to_vec();
            roots.extend(
                terms
                    .iter()
                    .enumerate()
                    .filter_map(|(j, &l)| (mask & (1 << j) != 0).then_some(l)),
            );
            assert_eq!(
                tables.refutes(&w, &groups, &roots, &c, &mut map),
                mask == 15
            );
        }
        // The same lane number in each table gives equal parities, but
        // the two words can independently choose different assignments.
        let mut roots = xs[..23].to_vec();
        roots.extend_from_slice(&ys[..23]);
        roots.push(!c.and(vec![x, y]).unwrap());
        roots.push(!c.and(vec![!x, !y]).unwrap());
        assert!(!tables.refutes(&w, &groups, &roots, &c, &mut map));
    }

    #[test]
    fn substitution_needs_both_implications_in_the_current_case() {
        let mut ts = Transys::new();
        let [x, y, z] = [(); 3].map(|_| ts.new_var().lit());
        let w = Window::new(&ts);
        let mut groups = vec![Cone::default(); w.stride];
        let mut cache = Cofactors::new(w.stride);
        let gate = cache.and(vec![y, z]).unwrap();
        for rhs in [gate, !gate, y, !y] {
            let left = !cache.and(vec![!x, rhs]).unwrap();
            let right = !cache.and(vec![x, !rhs]).unwrap();
            let mut both = vec![left, right, x];
            both.sort_unstable();
            let reduced = cache.substitute_inputs(&w, &groups, &both).unwrap();
            assert_eq!(reduced, if rhs == gate { vec![y, z] } else { vec![rhs] });
            assert!(cache.substitute_inputs(&w, &groups, &[x, left]).is_none());
            groups[idx(x)].word = 1;
            assert!(cache.substitute_inputs(&w, &groups, &both).is_none());
            groups[idx(x)].word = 0;
        }
    }

    #[test]
    fn a_second_pass_can_eliminate_a_shared_alias() {
        let mut ts = Transys::new();
        let [x, y, z] = [(); 3].map(|_| ts.new_var().lit());
        let w = Window::new(&ts);
        let mut groups = vec![Cone::default(); w.stride];
        groups[idx(z)].word = 1;
        let mut cache = Cofactors::new(w.stride);
        // Both pairs initially define x. Removing x exposes a relation
        // between y and the word bit z, including its polarity.
        for rhs in [z, !z] {
            let mut raw = vec![x];
            for other in [y, rhs] {
                raw.push(!cache.and(vec![x, !other]).unwrap());
                raw.push(!cache.and(vec![!x, other]).unwrap());
            }
            raw.sort_unstable();
            let first = cache.substitute_inputs(&w, &groups, &raw).unwrap();
            assert_eq!(first.len(), 3);
            let second = cache.substitute_inputs(&w, &groups, &first).unwrap();
            assert_eq!(second, [rhs]);
        }
    }

    #[test]
    fn simultaneous_substitution_preserves_models_even_for_cyclic_equalities() {
        let mut ts = Transys::new();
        let [x, y, z] = [(); 3].map(|_| ts.new_var().lit());
        let w = Window::new(&ts);
        let groups = vec![Cone::default(); w.stride];
        let mut cache = Cofactors::new(w.stride);
        for signs in 0..16 {
            let a = cache.and(vec![y.not_if(signs & 1 != 0), z]).unwrap();
            let b = cache.and(vec![x.not_if(signs & 2 != 0), !z]).unwrap();
            let mut raw = vec![];
            for (u, v) in [(x, a.not_if(signs & 4 != 0)), (y, b.not_if(signs & 8 != 0))] {
                raw.push(!cache.and(vec![u, !v]).unwrap());
                raw.push(!cache.and(vec![!u, v]).unwrap());
            }
            raw.sort_unstable();
            let reduced = cache.substitute_inputs(&w, &groups, &raw).unwrap();
            for bits in 0..8 {
                let mut values = vec![false; cache.size()];
                for (k, l) in [x, y, z].into_iter().enumerate() {
                    values[idx(l)] = bits & (1 << k) != 0;
                }
                for (j, args) in cache.nodes.iter().enumerate() {
                    values[2 * cache.frame + j] =
                        args.iter().all(|&l| values[idx(l)] == l.polarity());
                }
                let holds = |l: &Lit| values[idx(*l)] == l.polarity();
                assert!(!raw.iter().all(holds) || reduced.iter().all(holds));
            }
        }
    }

    #[test]
    fn satisfiable_reduction_still_needs_the_sample_cover() {
        use super::super::{Case, Refutations};
        let mut ts = Transys::new();
        let x = ts.new_var().lit();
        let y = ts.new_var().lit();
        let eq = !ts.rel.new_xor(x, y);
        let out = ts.rel.new_and([eq, x]);
        let w = Window::new(&ts);
        let mut groups = vec![Cone::default(); w.stride];
        groups[idx(y)].word = 1;
        let mut vals = vec![0; 2 * w.stride];
        set(&mut vals, eq);
        set(&mut vals, out);
        let mut cache = Refutations {
            shared: true,
            cofactors: Some(Cofactors::new(w.stride)),
            ..Default::default()
        };
        let mut map = CaseMap::default();
        let mut check = |samples: Option<&[Vec<Lit>]>| {
            w.check_case(&vals, &groups, &mut map, samples, Some(&mut cache), &|| {
                false
            })
        };
        // x = y and x admit a predecessor, but y = 0 rules it out.
        let Some(Case::Possible(cover)) = check(Some(&[vec![!y]])) else {
            panic!()
        };
        assert_eq!(cover, [vec![!y]]);
        // The sample-specific core must not exclude the next query.
        assert!(matches!(check(None), Some(Case::Possible(bits)) if bits.is_empty()));
        assert!(check(Some(&[vec![y]])).is_none());
    }

    #[test]
    fn partial_implications_are_not_functions() {
        let mut ts = Transys::new();
        let inputs: Vec<_> = (0..8).map(|_| ts.new_var().lit()).collect();
        let x = ts.new_var();
        ts.rel.add_rel(x, &[[!inputs[0], x.lit()]]);
        let y = ts.rel.new_and([!x.lit(), inputs[1]]);
        let and = ts.rel.new_and(inputs.iter().copied());
        let or = ts.rel.new_or(inputs.iter().copied());
        let xor = ts.rel.new_xor(inputs[1], inputs[2]);
        let w = Window::new(&ts);
        assert!(!determined(&w, x));
        for l in [and, or, xor] {
            assert!(determined(&w, l.var()));
        }
        let mut vals = vec![0; 2 * w.stride];
        set(&mut vals, y);
        let mut cache = Cofactors::new(w.stride);
        assert!(cache.roots(&w, &vals, &[], &[idx(y)]).is_none());
    }

    #[test]
    fn cofactors_agree_across_changing_strides_and_distinguish_frames() {
        let mut ts = Transys::new();
        let a = ts.new_var().lit();
        let b = ts.new_var().lit();
        let select = ts.new_var().lit();
        let out = ts.rel.new_ite(select, a, b);
        let mut cache = Cofactors::new(ts.rel.num_var());
        let mut residual = |ts: &Transys, frame: usize, choose_a: bool| {
            let w = Window::new(ts);
            let mut vals = vec![0; 2 * w.stride];
            set(&mut vals, w.at(select.not_if(!choose_a), frame));
            let target = w.at(out, frame);
            set(&mut vals, target);
            cache.roots(&w, &vals, &[], &[idx(target)]).unwrap()
        };
        let first = residual(&ts, 1, true);
        assert!(!first.is_empty());
        assert_ne!(first, residual(&ts, 0, true));
        assert_ne!(first, residual(&ts, 1, false));
        ts.rel.new_and([a, !b]);
        assert_eq!(first, residual(&ts, 1, true));
    }
}
