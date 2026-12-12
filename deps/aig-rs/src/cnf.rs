use crate::Aig;
use giputils::gvec::Gvec;
use giputils::hash::GHashMap;
use logicrs::{DagCnf, Lit, LitFixedVec, LitVvec, Var};

impl Aig {
    #[inline]
    fn get_root_refs(&self) -> Gvec<bool> {
        let mut refs = Gvec::from(vec![false; self.num_nodes() as _]);
        for l in self.latchs.iter() {
            refs[*l.next.var()] = true;
            if let Some(init) = &l.init {
                refs[*init.var()] = true;
            }
        }
        for l in self
            .constraints
            .iter()
            .chain(self.bads.iter())
            .chain(self.outputs.iter())
            .chain(self.justice.iter().flatten())
            .chain(self.fairness.iter())
        {
            refs[*l.var()] = true;
        }
        refs
    }

    pub fn cnf(&self, optimize: bool) -> DagCnf {
        let mut refs = self.get_root_refs();
        let mut ans = DagCnf::new();
        ans.new_var_to(Var(self.num_nodes() - 1));
        for i in self.nodes_range().rev() {
            if self.nodes[i].is_and() && refs[i] {
                let n = Var(i).lit();
                if optimize {
                    if let Some((xor0, xor1)) = self.is_xor(Var(i)) {
                        refs[*xor0.var()] = true;
                        refs[*xor1.var()] = true;
                        ans.add_rel_owned(n.var(), LitVvec::cnf_xor(n, xor0, xor1));
                        continue;
                    }
                    if let Some((c, t, e)) = self.is_ite(Var(i)) {
                        refs[*c.var()] = true;
                        refs[*t.var()] = true;
                        refs[*e.var()] = true;
                        ans.add_rel_owned(n.var(), LitVvec::cnf_ite(n, c, t, e));
                        continue;
                    }
                }
                let fanin0 = self.nodes[i].fanin0();
                let fanin1 = self.nodes[i].fanin1();
                refs[*fanin0.var()] = true;
                refs[*fanin1.var()] = true;
                ans.add_rel_owned(n.var(), LitVvec::cnf_and(n, &[fanin0, fanin1]));
            }
        }
        ans
    }

    /// Encode only the AIG nodes that survive gate recognition. The returned
    /// map translates original AIG variables to the dense CNF numbering; zero
    /// denotes an internal gate that was absorbed or is unreachable.
    pub fn cnf_compact(&self) -> (DagCnf, Gvec<Var>) {
        let mut refs = self.get_root_refs();
        // Count distinct parents in the recognized gate DAG, including an
        // extra use for external roots. Update these counts after each merge:
        // a shared descendant can become private as its parents are absorbed.
        let mut uses: Gvec<u32> = refs.iter().map(|&root| u32::from(root)).collect();
        for i in self.nodes_range().rev() {
            if !self.nodes[i].is_and() || !refs[i] {
                continue;
            }
            let mut mark = |v: Var| {
                refs[*v] = true;
                let index = usize::from(v);
                uses[index] += 1;
            };
            if let Some((x, y)) = self.is_xor(Var(i)) {
                mark(x.var());
                mark(y.var());
                continue;
            }
            if let Some((c, t, e)) = self.is_ite(Var(i)) {
                mark(c.var());
                mark(t.var());
                mark(e.var());
                continue;
            }
            let (a, b) = self.nodes[i].fanin();
            mark(a.var());
            if b.var() != a.var() {
                mark(b.var());
            }
        }

        let mut absorbed = Gvec::from(vec![false; self.num_nodes() as _]);
        let mut relations = Vec::new();
        let mut cache = Patterns::default();
        for i in self.nodes_range().rev() {
            if !self.nodes[i].is_and() || !refs[i] || absorbed[i] {
                continue;
            }
            let n = Var(i);
            let parent = self.gate(n);
            if uses[i] == 0 {
                for dep in parent.deps() {
                    uses[*dep] -= 1;
                }
                continue;
            }
            let mut binding = None;
            for child in parent.deps().rev() {
                if uses[*child] != 1 || !self.nodes[*child].is_and() {
                    continue;
                }
                let def = self.gate(child);
                let candidate = cache.bind(n, parent, Some((child, def)));
                if cache.patterns[candidate.pattern].accepted {
                    for dep in parent.deps().chain(def.deps()) {
                        uses[*dep] -= 1;
                    }
                    for dep in candidate.deps(&cache) {
                        uses[*dep] += 1;
                    }
                    binding = Some(candidate);
                    absorbed[*child] = true;
                    break;
                }
            }
            relations.push(binding.unwrap_or_else(|| cache.bind(n, parent, None)));
        }

        // Resolution can remove dependencies altogether (e.g. equal mux
        // branches). Recompute reachability before assigning dense numbers.
        refs = self.get_root_refs();
        for binding in &relations {
            if refs[*binding.output()] {
                for dep in binding.deps(&cache) {
                    refs[*dep] = true;
                }
            }
        }
        let mut map = Gvec::from(vec![Var::CONST; self.num_nodes() as _]);
        let mut count = 0;
        for i in self.nodes_range() {
            if self.nodes[i].is_leaf() || (self.nodes[i].is_and() && refs[i] && !absorbed[i]) {
                count += 1;
                map[i] = Var::new(count);
            }
        }
        let mut ans = DagCnf::new();
        ans.new_var_to(Var::new(count));
        for binding in relations.into_iter().rev() {
            if refs[*binding.output()] {
                binding.emit(&cache, &map, &mut ans);
            }
        }
        (ans, map)
    }

    fn gate(&self, n: Var) -> Gate {
        if let Some((x, y)) = self.is_xor(n) {
            Gate::Xor(x, y)
        } else if let Some((c, t, e)) = self.is_ite(n) {
            Gate::Ite(c, t, e)
        } else {
            let (a, b) = self.nodes[*n].fanin();
            Gate::And(a, b)
        }
    }
}

// The local resolution problem contains one parent and at most one
// private child. Its CNF depends on the gate types, operand polarities,
// equality and ordering of variables, not on absolute variable numbers.
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum Gate {
    And(Lit, Lit),
    Xor(Lit, Lit),
    Ite(Lit, Lit, Lit),
}
impl Gate {
    fn map(self, mut f: impl FnMut(Lit) -> Lit) -> Self {
        match self {
            Self::And(a, b) => Self::And(f(a), f(b)),
            Self::Xor(a, b) => Self::Xor(f(a), f(b)),
            Self::Ite(c, t, e) => Self::Ite(f(c), f(t), f(e)),
        }
    }
    fn deps(self) -> impl DoubleEndedIterator<Item = Var> {
        let mut vars = match self {
            Self::And(a, b) | Self::Xor(a, b) => [a.var(), b.var(), Var::NONE],
            Self::Ite(c, t, e) => [c.var(), t.var(), e.var()],
        };
        vars.sort_unstable();
        (0..3).filter_map(move |i| {
            (vars[i] != Var::NONE && (i == 0 || vars[i] != vars[i - 1])).then_some(vars[i])
        })
    }
    fn cnf(self, n: Var) -> LitVvec {
        let mut rel = match self {
            Self::And(a, b) => LitVvec::cnf_and(n.lit(), &[a, b]),
            Self::Xor(a, b) => LitVvec::cnf_xor(n.lit(), a, b),
            Self::Ite(c, t, e) => LitVvec::cnf_ite(n.lit(), c, t, e),
        };
        for clause in rel.iter_mut() {
            clause.sort_unstable();
        }
        rel
    }
}

const OUTPUT: Var = Var(7);
struct Binding {
    vars: [Var; 8],
    pattern: usize,
}
struct Pattern {
    clauses: LitVvec,
    deps: Vec<Var>,
    accepted: bool,
}
#[derive(Default)]
struct Patterns {
    index: GHashMap<(Gate, Option<(Var, Gate)>), usize>,
    patterns: Vec<Pattern>,
}
impl Patterns {
    fn bind(&mut self, output: Var, parent: Gate, child: Option<(Var, Gate)>) -> Binding {
        let mut vars = [Var::NONE; 8];
        vars[0] = Var::CONST;
        vars[7] = output;
        let mut end = 1;
        for v in parent
            .deps()
            .chain(child.into_iter().flat_map(|(_, g)| g.deps()))
        {
            if !vars[..end].contains(&v) {
                vars[end] = v;
                end += 1;
            }
        }
        vars[1..end].sort_unstable();
        let slot = |v: Var| Var::new(vars[..end].iter().position(|&x| x == v).unwrap());
        let rename = |l: Lit| l.map_var(slot);
        let key = (
            parent.map(rename),
            child.map(|(v, g)| (slot(v), g.map(rename))),
        );
        let pattern = *self.index.entry(key).or_insert_with(|| {
            let mut clauses = key.0.cnf(OUTPUT);
            let mut accepted = true;
            if let Some((v, g)) = key.1 {
                let def = g.cnf(v);
                let next = inline_gate(&clauses, v, &def);
                accepted = next.num_lit() <= clauses.num_lit() + def.num_lit();
                clauses = next;
            }
            let deps = relation_deps(&clauses, OUTPUT);
            let id = self.patterns.len();
            self.patterns.push(Pattern {
                clauses,
                deps,
                accepted,
            });
            id
        });
        Binding { vars, pattern }
    }
}

impl Binding {
    fn deps<'a>(&'a self, cache: &'a Patterns) -> impl Iterator<Item = Var> + 'a {
        cache.patterns[self.pattern]
            .deps
            .iter()
            .map(|v| self.vars[usize::from(*v)])
    }
    fn output(&self) -> Var {
        self.vars[7]
    }
    fn emit(&self, cache: &Patterns, map: &Gvec<Var>, ans: &mut DagCnf) {
        let clauses = &cache.patterns[self.pattern].clauses;
        let rel = clauses.iter().map(|clause| {
            // Resolving two clauses of at most three literals removes
            // one pivot from each.
            let mut lits = [Lit::FALSE; 4];
            for (i, &l) in clause.iter().enumerate() {
                lits[i] = l.map_var(|v| {
                    let original = self.vars[usize::from(v)];
                    let mapped = map[*original];
                    assert!(original.is_constant() || !mapped.is_constant());
                    mapped
                });
            }
            LitFixedVec::from(&lits[..clause.len()])
        });
        ans.add_rel_owned(map[*self.output()], rel);
    }
}

fn relation_deps(rel: &LitVvec, output: Var) -> Vec<Var> {
    let mut deps: Vec<_> = rel
        .iter()
        .flatten()
        .map(|l| l.var())
        .filter(|&v| v != output)
        .collect();
    deps.sort_unstable();
    deps.dedup();
    deps
}

/// Eliminate a gate from the conjunction of parent and definition. Every
/// resolvent retains the parent's output, as required by DagCnf. The caller
/// must substitute all parents before removing the gate's own definition.
fn inline_gate(parent: &LitVvec, child: Var, definition: &LitVvec) -> LitVvec {
    let mut result = LitVvec::new();
    for clause in parent.iter() {
        let Some(pivot) = clause.iter().find(|l| l.var() == child) else {
            result.push(clause.clone());
            continue;
        };
        if clause.contains(&!(*pivot)) {
            continue; // A tautology must not become a constraint on resolution.
        }
        for other in definition.iter().filter(|c| c.contains(&!(*pivot))) {
            if let Some(resolvent) = clause.ordered_resolvent(other, child) {
                result.push(resolvent);
            }
        }
    }
    result.subsume_simplify();
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    // Exercise private children with repeated inputs, equal and opposite
    // mux branches, constants, permutations and shared descendants. The
    // compact relation must encode exactly one output for each assignment.
    #[test]
    fn resolved_patterns_preserve_all_gate_values() {
        let mut aig = Aig::new();
        let x = aig.new_input().lit();
        let y = aig.new_input().lit();
        let z = aig.new_input().lit();
        for a in [x, !x, y, !y, z, !z, Lit::FALSE, Lit::TRUE] {
            for b in [x, !x, y, !y, z, !z] {
                let c = aig.trivial_new_and_node(x, a);
                let d = aig.trivial_new_and_node(!x, b);
                let mux = aig.trivial_new_and_node(!c, !d);
                let e = aig.trivial_new_and_node(!mux, y);
                let out = aig.trivial_new_and_node(e, !z);
                aig.outputs.push(out);
            }
        }
        let (rel, map) = aig.cnf_compact();
        for bits in 0..8 {
            let mut values = vec![false; aig.num_nodes() as usize];
            let mut dense = vec![false; rel.num_var()];
            for (j, &input) in aig.inputs.iter().enumerate() {
                values[usize::from(input)] = bits >> j & 1 != 0;
            }
            let bit = |l: Lit, vals: &[bool]| vals[usize::from(l.var())] == l.polarity();
            for i in aig.nodes_range() {
                if aig.nodes[i].is_and() {
                    let (a, b) = aig.nodes[i].fanin();
                    values[i as usize] = bit(a, &values) && bit(b, &values);
                }
                let v = map[i];
                if v.is_constant() {
                    continue;
                }
                let expected = values[i as usize];
                let slot = usize::from(v);
                if !rel[v].is_empty() {
                    for value in [false, true] {
                        dense[slot] = value;
                        let ok = rel[v].iter().all(|c| c.iter().any(|&l| bit(l, &dense)));
                        assert_eq!(ok, value == expected);
                    }
                }
                dense[slot] = expected;
            }
            for &out in &aig.outputs {
                assert!(!map[*out.var()].is_constant());
                assert_eq!(bit(out, &values), bit(out.map_var(|v| map[*v]), &dense));
            }
        }
    }
}
