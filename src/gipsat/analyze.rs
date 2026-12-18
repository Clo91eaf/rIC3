use super::{
    DagCnfSolver,
    cdb::{CREF_NONE, CRef, Clause},
};
use derive_more::{Deref, DerefMut};
use logicrs::{Lit, LitVec, Var, VarMap};

#[derive(Clone, Copy, Debug, Default)]
pub enum Mark {
    #[default]
    Unseen,
    Seen,
    Removable,
    Failed,
}

#[derive(Default, Clone, Deref, DerefMut)]
pub struct Analyze {
    #[deref]
    #[deref_mut]
    mark: VarMap<Mark>,
    clear: Vec<Lit>,
}

impl Analyze {
    pub fn extend_to(&mut self, var: Var) {
        self.mark.extend_to(var)
    }

    #[inline]
    pub fn seen(&mut self, lit: Lit) -> bool {
        !matches!(self.mark[lit], Mark::Unseen)
    }

    #[inline]
    pub fn see(&mut self, lit: Lit) {
        self.mark[lit] = Mark::Seen;
        self.clear.push(lit);
    }

    #[inline]
    fn mark(&mut self, lit: Lit, m: Mark) {
        self.mark[lit] = m;
        self.clear.push(lit);
    }

    fn clear(&mut self) {
        for c in self.clear.iter() {
            self.mark[*c] = Mark::Unseen;
        }
        self.clear.clear();
    }
}

impl DagCnfSolver {
    #[inline]
    fn reason_clause(&self, l: Lit) -> Clause {
        let cid = self.assignment[l].reason;
        let mut clause = self.cdb.get(cid);
        if cid.binary() && clause[0].var() != l.var() {
            clause.swap(0, 1);
        }
        debug_assert_eq!(clause[0].var(), l.var());
        clause
    }

    fn lit_redundant(&mut self, lit: Lit) -> bool {
        debug_assert!(matches!(self.analyze[lit], Mark::Unseen | Mark::Seen));
        if self.assignment[lit].reason == CREF_NONE {
            return false;
        }
        let mut stack: Vec<(Lit, usize)> = vec![(lit, 1)];
        'a: while let Some((p, b)) = stack.pop() {
            let c = self.reason_clause(p);
            for i in b..c.len() {
                let l = c[i];
                if self.assignment[l].level == 0
                    || matches!(self.analyze[l], Mark::Seen | Mark::Removable)
                {
                    continue;
                }
                if self.assignment[l].reason == CREF_NONE || matches!(self.analyze[l], Mark::Failed)
                {
                    stack.push((p, 0));
                    for (l, _) in stack {
                        if matches!(self.analyze[l], Mark::Unseen) {
                            self.analyze.mark(l, Mark::Failed);
                        }
                    }
                    return false;
                }
                stack.push((p, i + 1));
                stack.push((l, 1));
                continue 'a;
            }
            if matches!(self.analyze[p], Mark::Unseen) {
                self.analyze.mark(p, Mark::Removable);
            }
        }
        true
    }

    fn minimal_learnt(&mut self, mut learnt: LitVec) -> LitVec {
        let mut now = 1;
        for i in 1..learnt.len() {
            if !self.lit_redundant(learnt[i]) {
                learnt[now] = learnt[i];
                now += 1
            }
        }
        learnt.truncate(now);
        learnt
    }

    pub fn analyze(&mut self, mut conflict: CRef) -> (LitVec, usize) {
        let mut learnt = LitVec::from([Lit::default()]);
        let mut path = 0;
        let mut trail_idx = self.trail.len() - 1;
        let mut resolve_lit = None;
        loop {
            self.cdb.bump(conflict);
            let cref = match resolve_lit {
                Some(l) => self.reason_clause(l),
                None => self.cdb.get(conflict),
            };
            let begin = usize::from(resolve_lit.is_some());
            for lit in begin..cref.len() {
                let lit = cref[lit];
                if !self.analyze.seen(lit) && self.assignment[lit].level > 0 {
                    if lit.var() != self.constrain_act {
                        self.vsids.bump(lit.var());
                    }
                    self.analyze[lit] = Mark::Seen;
                    if self.assignment[lit].level >= self.highest_level() as u32 {
                        path += 1;
                    } else {
                        learnt.push(lit);
                    }
                }
            }
            while !self.analyze.seen(self.trail[trail_idx]) {
                trail_idx -= 1;
            }
            self.analyze[self.trail[trail_idx]] = Mark::Unseen;
            resolve_lit = Some(self.trail[trail_idx]);
            path -= 1;
            if path == 0 {
                break;
            }
            conflict = self.assignment[self.trail[trail_idx]].reason;
        }
        learnt[0] = !resolve_lit.unwrap();
        self.analyze.clear.extend_from_slice(&learnt);
        learnt = self.minimal_learnt(learnt);
        self.analyze.clear();
        let btl = if learnt.len() == 1 {
            0
        } else {
            let max_idx = (1..learnt.len())
                .max_by_key(|idx| self.assignment[learnt[*idx]].level)
                .unwrap();
            learnt.swap(1, max_idx);
            self.assignment[learnt[1]].level
        };
        (learnt, btl as usize)
    }

    pub fn analyze_unsat_core(&mut self, mut p: Lit) {
        self.unsat_core.clear();
        self.unsat_core.insert(p);
        if self.highest_level() == 0 {
            return;
        }
        self.analyze.see(p);
        for i in (self.pos_in_trail[0]..self.trail.len() as u32).rev() {
            p = self.trail[i];
            if self.analyze.seen(p) {
                if self.assignment[p].reason != CREF_NONE {
                    let c = self.reason_clause(p);
                    for l in 1..c.len() {
                        let l = c[l];
                        if self.assignment[l].level > 0 {
                            self.analyze.see(l);
                        }
                    }
                } else {
                    self.unsat_core.insert(p);
                }
            }
        }
        self.analyze.clear();
    }
}
