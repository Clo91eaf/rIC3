//! Recover arithmetic from the weighted sum of an equality's output bits.
//! Integer coefficients wrap modulo 2^64. Each AIG variable is Boolean,
//! so duplicate factors in a monomial can be removed.
pub(crate) mod guarded;
use crate::transys::{Transys, TransysIf};
use logicrs::{Lit, Var};
use std::{collections::BTreeMap, num::Wrapping};

type Coeff = Wrapping<u64>;
type Polynomial = BTreeMap<Vec<Var>, Coeff>;
type And = (Lit, Lit);

fn ordered(a: Lit, b: Lit) -> And {
    (a.max(b), a.min(b))
}

pub(crate) struct Circuit {
    pub(crate) gates: Vec<Option<And>>,
}

impl Circuit {
    pub(crate) fn read(ts: &Transys) -> Option<Self> {
        let mut gates = vec![None; ts.rel.num_var()];
        for (v, clauses) in ts.rel.iter().skip(1) {
            if clauses.is_empty() {
                continue;
            }
            if clauses.len() != 3 {
                return None;
            }
            let mut operands = Vec::new();
            for clause in clauses {
                let (&out, args) = clause.as_slice().split_last()?;
                if out == !v.lit() && args.len() == 1 {
                    operands.push(args[0]);
                }
            }
            let &[a, b] = operands.as_slice() else {
                return None;
            };
            if a.var() >= v
                || b.var() >= v
                || !clauses.iter().any(|c| {
                    c.len() == 3 && c[2] == v.lit() && ordered(!c[0], !c[1]) == ordered(a, b)
                })
            {
                return None;
            }
            let gate = ordered(a, b);
            gates[usize::from(v)] = Some(gate);
        }
        Some(Self { gates })
    }
    pub(crate) fn gate(&self, l: Lit) -> Option<And> {
        if !l.polarity() {
            return None;
        }
        self.gates[usize::from(l.var())]
    }
    fn xor(&self, l: Lit) -> Option<And> {
        let (p, q) = self.gate(l)?;
        let (a, b) = self.gate(!p)?;
        (self.gate(!q)? == ordered(!a, !b)).then_some((a, b))
    }
    // A positive AND of 64 XORs is true exactly when the two
    // words (!a_i) and (b_i) agree. The order of the bits is a
    // proposal only. Each comparison must occur in the decomposition.
    fn comparisons(&self, root: Lit) -> Option<Vec<And>> {
        self.columns(root, 64)
    }
    fn columns(&self, root: Lit, width: usize) -> Option<Vec<And>> {
        let mut stack = vec![root];
        let mut bits = Vec::new();
        while let Some(l) = stack.pop() {
            if let Some(bit) = self.xor(l) {
                bits.push(bit);
            } else {
                let (a, b) = self.gate(l)?;
                stack.extend([b, a]);
            }
            if bits.len() + stack.len() > width {
                return None;
            }
        }
        (bits.len() == width).then_some(bits)
    }
    fn difference(&self, bits: &[And]) -> Option<Polynomial> {
        self.expand(bits, 100000, 32000, 16)
    }
    fn expand(
        &self,
        bits: &[And],
        steps: usize,
        terms: usize,
        degree: usize,
    ) -> Option<Polynomial> {
        let mut coeff = vec![Wrapping(0u64); self.gates.len()];
        let mut c = Wrapping(0u64);
        let mut add = |term: Lit, w: Coeff| {
            let entry = &mut coeff[usize::from(term.var())];
            if term.polarity() {
                *entry += w;
            } else {
                c += w;
                *entry -= w;
            }
        };
        for (i, &(a, b)) in bits.iter().enumerate() {
            let w = Wrapping(1 << i);
            add(!a, w);
            add(b, -w);
        }
        // Expand the weighted difference across all columns at once.
        // Shared carry terms cancel before their fanins are substituted.
        let mut poly = Polynomial::new();
        poly.insert(vec![], c);
        for (i, &v) in coeff.iter().enumerate().skip(1) {
            if v.0 != 0 {
                poly.insert(vec![Var::new(i)], v);
            }
        }
        // Substitute the remaining AND definitions in reverse topological
        // order. Stop if expansion ceases to be sparse.
        let mut result = Polynomial::new();
        for _ in 0..steps {
            let Some((mut monomial, w)) = poly.pop_last() else {
                return Some(result);
            };
            if w.0 == 0 {
                continue;
            }
            let Some(&top) = monomial.first() else {
                result.insert(monomial, w);
                continue;
            };
            let Some((a, b)) = self.gate(top.lit()) else {
                if monomial.len() > 2 || monomial.iter().any(|v| self.gate(v.lit()).is_some()) {
                    return None;
                }
                result.insert(monomial, w);
                continue;
            };
            if poly.len() > terms || monomial.len() > degree {
                return None;
            }
            monomial.remove(0);
            let mut put = |vars: &[Var], weight: Coeff| {
                if vars.iter().any(|v| v.is_constant()) {
                    return;
                }
                let mut product = monomial.clone();
                product.extend_from_slice(vars);
                product.sort_unstable_by(|a, b| b.cmp(a));
                product.dedup();
                *poly.entry(product).or_default() += weight;
            };
            if !a.polarity() && !b.polarity() {
                put(&[], w)
            }
            if !a.polarity() {
                put(&[b.var()], if b.polarity() { w } else { -w });
            }
            if !b.polarity() {
                put(&[a.var()], if a.polarity() { w } else { -w });
            }
            put(
                &[a.var(), b.var()],
                if a.polarity() == b.polarity() { w } else { -w },
            );
        }
        None
    }
}

// Match all coefficients, including the constant and the sign bit of z.
// Equality of the compared words then means z*(x-y)-x+1 == 0 modulo 2^64.
fn identity(p: &Polynomial, x: &[Lit], y: &[Lit], z: &[Lit]) -> bool {
    if p.get(&vec![]) != Some(&Wrapping(1)) {
        return false;
    }
    let mut count = 1;
    for (i, (&a, &b)) in x.iter().rev().zip(y.iter().rev()).enumerate() {
        if p.get(&vec![a.var()]) != Some(&-Wrapping(1 << i)) {
            return false;
        }
        count += 1;
        for (j, &c) in z.iter().rev().enumerate().take(64 - i) {
            let w = Wrapping(1 << (i + j));
            let w = if j + 1 == z.len() { -w } else { w };
            for (v, u) in [(a, w), (b, -w)] {
                let (l, r) = ordered(v, c);
                if p.get(&vec![l.var(), r.var()]) != Some(&u) {
                    return false;
                }
                count += 1;
            }
        }
    }
    count == p.len()
}

pub(crate) fn find_product_comparison(
    ts: &Transys,
    stop: &impl Fn() -> bool,
) -> Option<(Lit, usize, usize, usize)> {
    // The product template uses distinct leaves in two 64-bit words
    // and one 32-bit word. Only try word boundaries in this layout.
    if !(160..=512).contains(&ts.latch.len())
        || ts.latch.iter().any(|v| v.is_constant())
        || ts
            .latch
            .iter()
            .collect::<std::collections::HashSet<_>>()
            .len()
            != ts.latch.len()
    {
        return None;
    }
    let d = Circuit::read(ts)?;
    let mut budget = 16;
    let la: Vec<_> = ts.latch().map(|v| v.lit()).collect();
    let n = (la.len() - 2) % 32 + 2;
    for i in (1..d.gates.len()).rev() {
        let root = Var::new(i).lit();
        let Some(bits) = d.comparisons(root) else {
            continue;
        };
        if budget == 0 || stop() {
            break;
        }
        budget -= 1;
        let cone = ts.rel.fanins([root.var()]);
        if ts.input().any(|v| cone.contains(&v)) {
            continue;
        }
        if let Some(p) = d.difference(&bits) {
            for a in (n..=la.len() - 64).step_by(32) {
                for b in (n..=la.len() - 64).step_by(32) {
                    for c in (n..=la.len() - 32).step_by(32) {
                        if a.abs_diff(b) < 64
                            || (a..a + 64).contains(&c)
                            || (b..b + 64).contains(&c)
                        {
                            continue;
                        }
                        if identity(&p, &la[a..a + 64], &la[b..b + 64], &la[c..c + 32]) {
                            return Some((root, a, b, c));
                        }
                    }
                }
            }
        }
    }
    None
}

// A product has a unique coefficient of magnitude one, on the two
// low bits. Their neighbours include every other bit of each word.
// The power of two in a coefficient gives the other bit's position,
// even in signed columns and after negating the whole polynomial.
fn factors(p: &Polynomial, width: usize) -> Option<[Vec<Var>; 2]> {
    let (pair, _) = p.iter().find(|(k, w)| k.len() == 2 && w.0 & 1 == 1)?;
    let word = |low| {
        let mut bits = vec![Var::CONST; width];
        for (term, w) in p {
            if term.len() == 2 && term.contains(&low) {
                let slot = bits.get_mut(w.0.trailing_zeros() as usize)?;
                if !slot.is_constant() {
                    return None;
                }
                *slot = if term[0] == low { term[1] } else { term[0] };
            }
        }
        bits.reverse();
        bits.iter().all(|v| !v.is_constant()).then_some(bits)
    };
    Some([word(pair[1])?, word(pair[0])?])
}

fn multiply(p: &mut Polynomial, a: &[Var], b: &[Var], signed: bool) {
    for (i, &u) in a.iter().rev().enumerate() {
        for (j, &v) in b.iter().rev().enumerate().take(64 - i) {
            let w = Wrapping(1 << (i + j));
            let sign = signed && ((i + 1 == a.len()) ^ (j + 1 == b.len()));
            p.insert(vec![u.max(v), u.min(v)], if sign { -w } else { w });
        }
    }
}

fn same_zero_test(poly: &Polynomial, expected: &Polynomial) -> bool {
    poly == expected
        || (poly.len() == expected.len()
            && poly
                .iter()
                .all(|(term, weight)| expected.get(term) == Some(&-*weight)))
}

pub(crate) struct Shift {
    pub total: Lit,
    pub product: Lit,
    pub accumulator: Vec<Var>,
    pub operands: [Vec<Var>; 2],
    pub remaining: [Vec<Var>; 2],
    pub control: Vec<Var>,
}

fn recover(
    latches: &[Var],
    product: Lit,
    p: &Polynomial,
    total: Lit,
    q: &Polynomial,
) -> Option<Shift> {
    let mut z = vec![Var::CONST; 64];
    for (term, w) in p {
        if let [v] = term.as_slice() {
            *z.get_mut(w.0.trailing_zeros() as usize)? = *v;
        }
    }
    let operands = factors(p, 32)?;
    let mut target = Polynomial::new();
    multiply(&mut target, &operands[0], &operands[1], true);
    for (i, &v) in z.iter().enumerate() {
        target.insert(vec![v], -Wrapping(1 << i));
    }
    z.reverse();
    if !same_zero_test(p, &target) {
        return None;
    }
    let extra = q
        .iter()
        .filter(|(m, _)| !target.contains_key(*m))
        .map(|(m, &w)| (m.clone(), w))
        .collect();
    let remaining = factors(&extra, 64)?;
    let mut used = std::collections::HashSet::new();
    for &v in z
        .iter()
        .chain(operands.iter().flatten())
        .chain(remaining.iter().flatten())
    {
        if v.is_constant() || !used.insert(v) {
            return None;
        }
    }
    let control = latches
        .iter()
        .copied()
        .filter(|v| !used.contains(v))
        .collect::<Vec<_>>();
    if control.len() + used.len() != latches.len() {
        return None;
    }
    for w in target.values_mut() {
        *w = -*w;
    }
    multiply(&mut target, &remaining[0], &remaining[1], false);
    if !same_zero_test(q, &target) {
        return None;
    }
    Some(Shift {
        total,
        product,
        accumulator: z,
        operands,
        remaining,
        control,
    })
}

// Test z=ab and z+xy=ab by matching all coefficients, including
// truncated high columns and both sign bits. Word positions are inferred
// from the gates. Only the counter and program counter use latch order.
pub(crate) fn shift_tests(ts: &Transys) -> Option<Shift> {
    if !(290..=304).contains(&ts.latch.len())
        || ts.latch.iter().any(|v| v.is_constant())
        || ts
            .latch
            .iter()
            .collect::<std::collections::HashSet<_>>()
            .len()
            != ts.latch.len()
    {
        return None;
    }
    let circuit = Circuit::read(ts)?;
    let mut products = vec![];
    let mut totals = vec![];
    let mut budget = 16;
    for i in (1..circuit.gates.len()).rev() {
        let root = Var::new(i).lit();
        let Some(bits) = circuit.comparisons(root) else {
            continue;
        };
        if budget == 0 {
            break;
        }
        budget -= 1;
        if let Some(poly) = circuit.difference(&bits) {
            if poly.len() == 64 + 32 * 32 {
                products.push((root, poly));
            } else if poly.len() == 64 + 32 * 32 + 64 * 65 / 2 {
                totals.push((root, poly));
            }
        }
    }
    for (product, p) in &products {
        for (total, q) in &totals {
            if let Some(layout) = recover(&ts.latch, *product, p, *total, q) {
                return Some(layout);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recover_interleaved_products_and_reject_bad_column() {
        let latches = (1..=294).map(Var::new).collect::<Vec<_>>();
        let word = |start, n| (0..n).map(|i| latches[start + 2 * i]).collect::<Vec<Var>>();
        let a = word(0usize, 32usize);
        let b = word(1, 32);
        let x = word(64, 64);
        let y = word(65, 64);
        let z = latches[192..256].to_vec();
        let mut p = Polynomial::new();
        for (i, &v) in z.iter().rev().enumerate() {
            p.insert(vec![v], -Wrapping(1 << i));
        }
        multiply(&mut p, &a, &b, true);
        let mut q = p
            .iter()
            .map(|(k, w)| (k.clone(), -*w))
            .collect::<Polynomial>();
        multiply(&mut q, &x, &y, false);
        for weight in p.values_mut() {
            *weight = -*weight;
        }
        let check = |q: &Polynomial| recover(&latches, Lit::TRUE, &p, Lit::FALSE, q);
        let layout = check(&q).unwrap();
        assert_eq!(layout.accumulator, z);
        assert_eq!(layout.control, latches[256..]);
        assert!(layout.operands.contains(&a) && layout.operands.contains(&b));
        assert!(layout.remaining.contains(&x) && layout.remaining.contains(&y));
        *q.get_mut(&vec![y[40], x[39]]).unwrap() += Wrapping(1);
        assert!(check(&q).is_none());
    }

    #[test]
    fn product_matching_checks_signed_coefficients_and_stray_terms() {
        let word = |start, len| {
            (start..start + len)
                .map(|i| Var::new(i).lit())
                .collect::<Vec<_>>()
        };
        let x = word(1, 64);
        let y = word(65, 64);
        let z = word(129, 32);
        let mut p = Polynomial::new();
        p.insert(vec![], Wrapping(1));
        // Explicitly sign extend the multiplier before multiplying.
        let mut extended = vec![z[0]; 32];
        extended.extend_from_slice(&z);
        for (i, (&a, &b)) in x.iter().rev().zip(y.iter().rev()).enumerate() {
            p.insert(vec![a.var()], -Wrapping(1 << i));
            for (j, c) in extended.iter().rev().take(64 - i).enumerate() {
                let weight = Wrapping(1 << (i + j));
                *p.entry(vec![c.var(), a.var()]).or_default() += weight;
                *p.entry(vec![c.var(), b.var()]).or_default() -= weight;
            }
        }
        assert!(identity(&p, &x, &y, &z));
        assert!(!identity(&p, &y, &x, &z));
        let key = vec![z[0].var(), x[63].var()];
        let old = p.insert(key.clone(), Wrapping(1 << 31)).unwrap();
        assert!(!identity(&p, &x, &y, &z));
        p.insert(key, old);
        p.insert(vec![y[0].var()], Wrapping(1));
        assert!(!identity(&p, &x, &y, &z));
    }

    #[test]
    fn weighted_substitution_agrees_with_all_boolean_assignments() {
        let mut ts = Transys::new();
        let mut leaves = Vec::new();
        for _ in 0..4 {
            let v = ts.new_var();
            ts.add_input(v);
            leaves.push(v.lit());
        }
        let mut signals = leaves.clone();
        for i in 0..2 {
            let a = signals[i].not_if(i % 2 == 0);
            let b = signals[i + 2].not_if(i % 3 == 0);
            signals.push(ts.rel.new_and([a, b]));
        }
        let bits: Vec<_> = (0..64)
            .map(|i| {
                (
                    signals[i % 6].not_if(i % 3 == 1),
                    signals[(7 * i + 3) % 6].not_if(i % 4 == 0),
                )
            })
            .collect();
        let circuit = Circuit::read(&ts).unwrap();
        let polynomial = circuit.difference(&bits).unwrap();
        for input in 0..16 {
            let mut values = vec![false; ts.rel.num_var()];
            for (i, l) in leaves.iter().enumerate() {
                values[usize::from(l.var())] = input & (1 << i) != 0;
            }
            let val = |v: &[bool], l: Lit| v[usize::from(l.var())] == l.polarity();
            for (i, and) in circuit.gates.iter().enumerate() {
                if let Some(&(a, b)) = and.as_ref() {
                    values[i] = val(&values, a) && val(&values, b);
                }
            }
            let expected = bits.iter().enumerate().fold(0u64, |s, (i, &(a, b))| {
                s.wrapping_add(((!val(&values, a)) as u64) << i)
                    .wrapping_sub((val(&values, b) as u64) << i)
            });
            let actual = polynomial
                .iter()
                .filter(|(term, _)| term.iter().all(|v| values[usize::from(*v)]))
                .fold(0u64, |sum, (_, v)| sum.wrapping_add(v.0));
            assert_eq!(actual, expected);
        }
    }
}
