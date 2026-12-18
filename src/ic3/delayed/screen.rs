//! Screen a clearing relation on the two phases before specializing every
//! state update. This is only a heuristic and can omit environment constraints.
use crate::transys::{Transys, TransysIf, unroll::TransysUnroll};
use cadical::CaDiCaL;
use logicrs::{Lit, Var, satif::Satif};

// Allocate SAT variables only for the error and the queried state updates.
struct Window<'a> {
    ts: &'a Transys,
    u: TransysUnroll<Transys>,
    sat: CaDiCaL,
    map: Vec<Option<Lit>>,
    loaded: Vec<bool>,
}

impl<'a> Window<'a> {
    fn new(ts: &'a Transys) -> Self {
        let mut u = TransysUnroll::new(ts);
        u.unroll_to(2);
        let mut sat = CaDiCaL::new();
        sat.new_var_to(Var::CONST);
        sat.add_clause(&[Lit::TRUE]);
        let mut map = vec![None; usize::from(u.max_var) + 1];
        map[0] = Some(Var::CONST.lit());
        Self {
            ts,
            u,
            sat,
            map,
            loaded: vec![false; ts.rel.num_var() * 2],
        }
    }

    fn lit(&mut self, l: Lit, t: usize) -> Lit {
        let l = self.u.lit_next(l, t);
        self.map[usize::from(l.var())]
            .get_or_insert_with(|| self.sat.new_var().lit())
            .not_if(!l.polarity())
    }

    fn load(&mut self, vars: impl IntoIterator<Item = Var>, t: usize) {
        let mut clause = Vec::new();
        for v in vars {
            if std::mem::replace(
                &mut self.loaded[usize::from(v) + t * self.ts.rel.num_var()],
                true,
            ) {
                continue;
            }
            for c in &self.ts.rel[v] {
                clause.clear();
                for &l in c.iter() {
                    clause.push(self.lit(l, t));
                }
                self.sat.add_clause(&clause);
            }
        }
    }
}

pub(super) fn plausible(ts: &Transys, clk: usize, phase: &[i32]) -> Option<bool> {
    let mut w = Window::new(ts);
    let clock = ts.input.get(clk.checked_sub(1)?)?.lit();
    let low = w.lit(!clock, 0);
    let high = w.lit(clock, 1);
    w.sat.add_clause(&[low]);
    w.sat.add_clause(&[high]);
    let mut fixed = vec![false; ts.rel.num_var()];
    for &j in phase {
        let v = *ts.latch.get((j.unsigned_abs() as usize).checked_sub(1)?)?;
        fixed[usize::from(v)] = true;
        let l = w.lit(v.lit().not_if(j < 0), 0);
        w.sat.add_clause(&[l]);
    }
    // When the first half fails, a field must be true and its slot empty.
    let bad = ts.bad[0];
    let cone = ts.rel.fanins([bad.var()]);
    let near = ts
        .latch()
        .filter(|&v| !fixed[usize::from(v)] && cone.contains(&v))
        .collect::<Vec<_>>();
    if near.len() > 128 {
        return Some(false);
    }
    w.load(cone, 0);
    let bad = w.lit(bad, 0);
    if !w.sat.solve_limited(&[bad], 200)? {
        return Some(false);
    }
    let (mut pos, mut neg) = (vec![], vec![]);
    for v in near {
        let x = w.lit(v.lit(), 0);
        if !w.sat.solve_limited(&[bad, !x], 200)? {
            pos.push(v.lit());
        }
        if !w.sat.solve_limited(&[bad, x], 200)? {
            neg.push(v.lit());
        }
    }
    if pos.is_empty() || neg.is_empty() {
        return Some(false);
    }
    // Trace only these updates back through both halves of the clock.
    let second = ts
        .rel
        .fanins(pos.iter().chain(&neg).map(|&x| ts.next(x).var()));
    let first = ts.rel.fanins(
        ts.latch()
            .filter(|v| second.contains(v))
            .map(|v| ts.next(v.lit()).var()),
    );
    w.load(first, 0);
    w.load(second, 1);
    for x in pos {
        let field = w.lit(x, 2);
        for &b in &neg {
            let occupied = w.lit(b, 2);
            let was_occupied = w.lit(b, 0);
            // The field and slot can be set together, and clearing a live
            // slot must clear the field too. Reject vacuous implications.
            if w.sat.solve_limited(&[field, occupied], 200)?
                && !w
                    .sat
                    .solve_limited(&[was_occupied, field, !occupied], 200)?
            {
                return Some(true);
            }
        }
    }
    Some(false)
}
