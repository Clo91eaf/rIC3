//! Combine a forward invariant for a loop that permutes byte values
//! with a backward closure for another loop. The suggested locations,
//! byte boundaries and ordering hypotheses are never trusted.
use super::super::partition::Samples;
use super::{Frame, Prop, idx};
use crate::{
    BlProof,
    transys::{Transys, TransysIf},
};
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};

fn eligible(ts: &Transys, valid: Lit, header: &[Lit]) -> bool {
    ts.bad.len() == 1
        && ts.constraint.is_empty()
        && ts.init.len() == 2
        && (128..=1024).contains(&ts.latch.len())
        && (2..=6).contains(&header.len())
        && ts.rel.num_var() <= 1_500_000
        && ts.next(ts.latch[0].lit()) == valid
        && ts.next(ts.latch[1].lit()) == Lit::TRUE
        && header
            .iter()
            .rev()
            .map(|x| x.var())
            .eq(ts.latch().skip(2).take(header.len()))
        && ts
            .latch()
            .skip(2)
            .all(|v| ts.input.contains(&ts.next(v.lit()).var()))
}

fn location(t: &Transys, bits: usize, pc: usize) -> Vec<Lit> {
    t.latch()
        .take(bits + 2)
        .enumerate()
        .map(|(i, v)| v.lit().not_if(i >= 2 && pc >> (bits + 1 - i) & 1 == 0))
        .collect()
}

// Sample an entry or a loop step with the destination fixed to location 1.
// Nothing from this restricted search is assumed during verification.
struct Edge {
    s: CaDiCaL,
    state: Vec<Lit>,
    next: Vec<Lit>,
}
impl Edge {
    fn new(t: &Transys, bits: usize, pc: usize) -> Option<Self> {
        let mut p = Prop::new(t);
        let valid = t.next(t.latch[0].lit());
        for x in location(t, bits, pc) {
            p.set(x);
        }
        for x in location(t, bits, 1).into_iter().skip(2) {
            p.set(t.next(x.var().lit()).not_if(!x.polarity()));
        }
        if p.eval(valid, 0) < 0 {
            return None;
        }
        let mut s = CaDiCaL::new();
        s.new_var_to(Var::CONST);
        s.add_clause(&[Lit::TRUE]);
        let mut f = Frame::new(t);
        f.emit(&p, &mut s, vec![valid])?;
        let mut map = |x: Lit| match p.get(x) {
            0 => f.map(&mut s, x),
            z => Lit::constant(z > 0),
        };
        let a = map(valid);
        let state = t.latch().map(|v| map(v.lit())).collect();
        let next = t.latch().map(|v| map(t.next(v.lit()))).collect();
        s.add_clause(&[a]);

        Some(Self { s, state, next })
    }

    // Repeatedly require a change in at least one bit that has so far
    // always agreed with the first successor. This consumes the solver.
    fn fixed(mut self) -> Option<Vec<bool>> {
        if !self.s.solve_limited(&[], 2000)? {
            return None;
        }
        let d = self
            .next
            .iter()
            .map(|&x| x.not_if(self.s.sat_value(x).unwrap_or(false)))
            .collect::<Vec<_>>();
        let mut same = vec![true; d.len()];
        for _ in 0..100 {
            let diff = d
                .iter()
                .zip(&same)
                .filter_map(|(&x, &keep)| keep.then_some(x))
                .collect::<Vec<_>>();
            self.s.add_clause(&diff);
            if !self.s.solve_limited(&[], 2000)? {
                return Some(same);
            }
            for (v, &x) in same.iter_mut().zip(&d) {
                if self.s.sat_value(x) == Some(true) {
                    *v = false
                }
            }
        }
        None
    }

    fn solve(&mut self, ass: &[Lit]) -> Option<Vec<bool>> {
        if !self.s.solve_limited(ass, 2000)? {
            return None;
        }
        Some(
            self.next
                .iter()
                .map(|&x| self.s.sat_value(x).unwrap_or(false))
                .collect(),
        )
    }
}

fn val(x: &[bool], i: usize) -> u8 {
    x[i..i + 8].iter().fold(0, |z, &b| z * 2 + b as u8)
}

fn less(t: &mut Transys, x: &[Lit], y: &[Lit]) -> Lit {
    let mut r = Lit::FALSE;
    for (&a, &b) in x.iter().zip(y).rev() {
        let less = t.rel.new_and([!a, b]);
        let same = !t.rel.new_xor(a, b);
        let l = t.rel.new_and([same, r]);
        r = t.rel.new_or([l, less]);
    }
    r
}

fn learn(t: &mut Transys, bits: usize, stop: &impl Fn() -> bool) -> Option<Lit> {
    let fixed = Edge::new(t, bits, 0)?.fixed()?;
    let mut entry = Edge::new(t, bits, 0)?;
    let mut step = Edge::new(t, bits, 1)?;
    let prefix = bits + 2;
    let bytes = (prefix..=fixed.len() - 8)
        .step_by(8)
        .filter(|&i| fixed[i] && fixed[i + 1..i + 8].iter().all(|&b| !b))
        .collect::<Vec<_>>();

    let mut tags = vec![];
    let mut ass = vec![];
    // Use distinct non-boundary values as markers. A copied byte can
    // later be expressed as equality to a stable register, with no
    // concrete marker value appearing in that equality.
    let keys = [27u8, 52, 91];
    for &i in &bytes {
        if tags.len() == 3 {
            break;
        }
        let n = ass.len();
        for j in 0..8 {
            ass.push(entry.next[i + j].not_if(keys[tags.len()] >> (7 - j) & 1 == 0));
        }
        if entry.solve(&ass).is_some() {
            tags.push(i)
        } else {
            ass.truncate(n)
        }
    }
    if tags.len() != 3 {
        return None;
    }
    let mut all = vec![];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let mut ass = vec![];
        for (&i, k) in tags.iter().zip(order) {
            for j in 0..8 {
                ass.push(entry.next[i + j].not_if(keys[k] >> (7 - j) & 1 == 0));
            }
        }
        let mut st = entry.solve(&ass)?;
        let mut group = vec![st.clone()];
        for _ in 0..12 {
            if stop() {
                return None;
            }
            let cube = step
                .state
                .iter()
                .zip(&st)
                .map(|(&x, &b)| x.not_if(!b))
                .collect::<Vec<_>>();
            let Some(next) = step.solve(&cube) else { break };
            group.push(next.clone());
            st = next;
        }
        all.push(group)
    }
    // For each marker find a register that retains the entry value
    // through every sampled permutation, including the loop back edge.
    let stable = tags
        .iter()
        .map(|&a| {
            bytes.iter().copied().find(|&i| {
                all.iter()
                    .all(|g| g.iter().all(|s| val(s, i) == val(&g[0], a)))
            })
        })
        .collect::<Option<Vec<_>>>()?;

    let l = t.latch().map(|v| v.lit()).collect::<Vec<_>>();
    // Generalize each sample to any three ordered, nonnegative bytes.
    // Try both alignments because control bits may separate byte arrays.
    let mut rows = vec![];
    for group in all {
        let mut order = stable.clone();
        order.sort_by_key(|&i| val(&group[0], i));
        let mut bounds = order.iter().map(|&i| !l[i]).collect::<Vec<_>>();
        for w in order.windows(2) {
            bounds.push(less(t, &l[w[0]..w[0] + 8], &l[w[1]..w[1] + 8]));
        }
        let bound = t.rel.new_and(bounds);
        for s in group {
            let mut r = vec![bound];
            let mut i = prefix;
            while i < l.len() {
                if i + 8 <= l.len()
                    && ((i - prefix).is_multiple_of(8) || (l.len() - i).is_multiple_of(8))
                    && let Some(k) = keys.iter().position(|&x| x == val(&s, i))
                {
                    for j in 0..8 {
                        r.push(!t.rel.new_xor(l[i + j], l[order[k] + j]));
                    }
                    i += 8;
                } else {
                    if fixed[i] || bytes.iter().any(|&a| a <= i && i < a + 8) {
                        r.push(l[i].not_if(!s[i]));
                    }
                    i += 1;
                }
            }
            rows.push(t.rel.new_and(r));
        }
    }
    Some(t.rel.new_or(rows))
}

fn verify(t: &Transys, bits: usize, region: &[Lit], stop: &impl Fn() -> bool) -> Option<()> {
    let v = t.latch[0].lit();
    let bad = t.bad[0];
    let l = t.latch().map(|v| v.lit()).collect::<Vec<_>>();
    let mut p = Prop::new(t);
    let mut p2 = Prop::new(t);
    // Partition on the validity and reset bits. With both high, check
    // every location except the cube already covered by backward closure.
    let reset = l[1];
    let cases = [vec![!v, !reset], vec![!v, reset], vec![v, !reset]]
        .into_iter()
        .chain(
            (0..(1usize << bits))
                .map(|pc| location(t, bits, pc))
                .filter(|cube| cube.as_slice() != region),
        );
    for case in cases {
        if stop() {
            return None;
        }
        p.reset();
        p2.reset();
        for x in case {
            p.set(x);
        }
        // Only evaluate consequences of this case. Every unresolved
        // successor latch is tied to its actual driver in the first frame.
        if p.eval(bad, 0) > 0 {
            continue;
        }
        let mut s = CaDiCaL::new();
        s.new_var_to(Var::CONST);
        s.add_clause(&[Lit::TRUE]);
        let mut a = Frame::new(t);
        let mut b = Frame::new(t);
        let mut roots = vec![bad];
        for &x in &l {
            let y = t.next(x);
            let z = p.eval(y, 0);
            if z != 0 {
                p2.set(x.not_if(z < 0));
            } else {
                roots.push(y);
                b.mapping[idx(x)] = Some(a.map(&mut s, y));
            }
        }
        let out = p2.eval(bad, 0);
        if out < 0 {
            continue;
        }
        if p.get(bad) == 0 {
            let q = a.map(&mut s, bad);
            s.add_clause(&[!q]);
        }
        if out == 0 {
            let q = b.map(&mut s, bad);
            s.add_clause(&[q]);
        }
        a.emit(&p, &mut s, roots)?;
        b.emit(&p2, &mut s, vec![bad])?;

        if s.solve_limited(&[], 20000)? {
            return None;
        }
    }
    Some(())
}

pub(in crate::ic3::guided) fn prove(
    ts: &Transys,
    valid: Lit,
    header: &[Lit],
    input: usize,
    stop: impl Fn() -> bool,
) -> Option<BlProof> {
    if stop() || !eligible(ts, valid, header) {
        return None;
    }
    let bits = header.len();
    let mut t = ts.clone();
    let inv = learn(&mut t, bits, &stop)?;
    let mut failure = location(ts, bits, 1);
    failure.push(!inv);
    let fail = t.rel.new_and(failure);
    let invalid = t.rel.new_and([t.latch[0].lit(), !t.latch[1].lit()]);
    let old = t.bad[0];
    t.bad[0] = t.rel.new_or([old, fail, invalid]);
    let region = location(ts, bits, 2);
    let candidate = Samples::conditional(t, &region, input, &stop)?;
    verify(&candidate, bits, &region, &stop)?;
    Some(BlProof::new(candidate))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_backward_cube_can_skip_the_step_check() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        for _ in 0..4 {
            let v = ts.new_var();
            ts.add_latch(v, None, v.lit());
        }
        let error = ts.new_var();
        ts.add_latch(error, Some(Lit::FALSE), Lit::FALSE);
        ts.bad.push(error.lit());
        let region = location(&ts, 2, 2);
        assert!(verify(&ts, 2, &region, &|| false).is_some());
        assert!(verify(&ts, 2, &region, &|| true).is_none());

        for code in 0..16 {
            let mut guard: Vec<_> = ts
                .latch()
                .take(4)
                .enumerate()
                .map(|(i, v)| v.lit().not_if(code >> (3 - i) & 1 == 0))
                .collect();
            guard.push(!input.lit());
            let step = ts.rel.new_and(guard);
            ts.next.insert(error, step);
            assert_eq!(verify(&ts, 2, &region, &|| false).is_some(), code == 0b1110);
            assert!(verify(&ts, 2, &[], &|| false).is_none());
        }
    }

    #[test]
    fn a_successor_uses_fresh_inputs_and_actual_latch_drivers() {
        let mut ts = Transys::new();
        let input = ts.new_var();
        ts.add_input(input);
        for _ in 0..4 {
            let v = ts.new_var();
            ts.add_latch(v, None, v.lit());
        }
        let x = ts.new_var();
        ts.add_latch(x, None, !input.lit());
        ts.bad.push(ts.rel.new_and([x.lit(), input.lit()]));
        assert!(verify(&ts, 2, &[], &|| false).is_none());
        ts.next.insert(x, Lit::FALSE);
        assert!(verify(&ts, 2, &[], &|| false).is_some());
    }
}
