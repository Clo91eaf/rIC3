use super::{Transys, TransysIf};
use crate::{
    config::PreprocConfig,
    transys::{certify::Restore, frts::FrTs, scorr::Scorr},
};
use log::{debug, info};
use logicrs::{DagCnf, Lit, Var, VarRange, VarSet};

impl Transys {
    /// Simplify a single frame before encoding it repeatedly. Keep the
    /// transition interface and any internal signals queried separately,
    /// with the original numbering used for cross-frame references.
    pub(crate) fn simplified_relation(&self, extra: impl IntoIterator<Item = Lit>) -> DagCnf {
        let mut frozen = self.frozens();
        frozen.extend(extra.into_iter().map(|l| l.var()));
        self.rel.clone().simplify(frozen)
    }

    pub fn coi_refine(&mut self, rst: &mut Restore) {
        // The insertion order doubles as the work queue. Each variable
        // and its drivers are visited once, including feedback cycles.
        let mut mark = VarSet::new_with(self.max_var());
        for l in self
            .constraint
            .iter()
            .chain(self.bad.iter())
            .chain(self.justice.iter())
        {
            mark.insert(l.var());
        }
        if !self.justice.is_empty() {
            for &v in &self.latch {
                mark.insert(v);
            }
        }
        let mut pos = 0;
        while pos < mark.len() {
            let v = mark[pos];
            pos += 1;
            if let Some(n) = self.next.get(&v) {
                mark.insert(n.var());
            }
            if let Some(i) = self.init.get(&v) {
                mark.insert(i.var());
            }
            for &d in self.rel.dep(v) {
                mark.insert(d);
            }
        }
        for v in self.input.iter().chain(self.latch.iter()) {
            if !mark.has(*v) {
                self.init.remove(v);
                self.next.remove(v);
            }
        }
        self.input.retain(|i| mark.has(*i));
        self.latch.retain(|i| mark.has(*i));
        let mut removed = 0;
        for v in VarRange::new_inclusive(Var::CONST + 1, self.max_var()) {
            if !mark.has(v) {
                removed += self.rel[v].len();
                self.rel.del_rel(v);
                rst.remove(v);
            }
        }
        debug!("ts coi simplify: removed {removed} clauses");
    }

    pub fn rearrange(&mut self, rst: &mut Restore) {
        let mut additional = vec![Var::CONST];
        additional.extend(
            self.constraint
                .iter()
                .chain(self.bad.iter())
                .chain(self.justice.iter())
                .map(|l| l.var())
                .chain(self.input.iter().copied())
                .chain(self.latch.iter().copied()),
        );
        for l in self.latch.iter() {
            if let Some(i) = self.init.get(l) {
                additional.push(i.var());
            }
            if let Some(n) = self.next.get(l) {
                additional.push(n.var());
            }
        }
        let domain_map = self.rel.rearrange(additional);
        let map_lit = |l: Lit| Lit::new(domain_map[l.var()], l.polarity());
        self.input = self.input.iter().map(|v| domain_map[*v]).collect();
        self.latch = self.latch.iter().map(|v| domain_map[*v]).collect();
        self.init = self
            .init
            .iter()
            .map(|(v, i)| (domain_map[*v], map_lit(*i)))
            .collect();
        self.next = self
            .next
            .iter()
            .map(|(v, &n)| (domain_map[*v], map_lit(n)))
            .collect();
        self.bad = self.bad.map(map_lit);
        self.constraint = self.constraint.map(map_lit);
        self.justice = self.justice.map(map_lit);
        rst.filter_map_var(&|v| domain_map.get(&v).copied());
    }

    pub fn simplify(&mut self, rst: &mut Restore) {
        self.coi_refine(rst);
        let frozens = self.frozens();
        self.rel = std::mem::take(&mut self.rel).simplify(frozens.iter().copied());
        self.coi_refine(rst);
        self.constraint.retain(|l| !l.is_constant(true));
        self.constraint.sort();
        self.constraint.dedup();
        self.rearrange(rst);
    }
}

impl Transys {
    /// Preprocess the transition system in place. Takes `self` by value so the
    /// original copy is released as we go, instead of being cloned and then
    /// kept alive alongside the clone for the whole preprocessing pass.
    pub fn preproc(mut self, cfg: &PreprocConfig, mut rst: Restore) -> (Self, Restore) {
        if cfg.preproc {
            self.coi_refine(&mut rst);
            if cfg.bve {
                let frozens = self.frozens();
                self.rel = std::mem::take(&mut self.rel).simplify(frozens.iter().copied());
                self.coi_refine(&mut rst);
            }
            self.constraint.retain(|l| !l.is_constant(true));
            self.constraint.sort();
            self.constraint.dedup();
            self.rearrange(&mut rst);
            info!("trivial simplified ts: {}", self.statistic());
        }
        if cfg.preproc && cfg.scorr {
            let scorr = Scorr::new(self, cfg, rst);
            (self, rst) = scorr.scorr();
        }
        if cfg.preproc && cfg.frts {
            let frts = FrTs::new(self, cfg, rst);
            (self, rst) = frts.fr();
        }
        info!("preprocessed ts has {}", self.statistic());
        (self, rst)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cone_follows_initial_and_feedback_edges_and_restores_names() {
        let mut ts = Transys::new();
        let [unused, seed, data, x, y, dead] = std::array::from_fn(|_| ts.new_var());
        for v in [unused, seed, data] {
            ts.add_input(v);
        }
        let next = ts.rel.new_and([!x.lit(), data.lit()]);
        ts.add_latch(x, Some(!seed.lit()), y.lit());
        ts.add_latch(y, None, next);
        ts.add_latch(dead, None, unused.lit());
        ts.bad.push(x.lit());
        let mut restore = Restore::new(&ts);
        ts.coi_refine(&mut restore);
        assert_eq!(ts.input, [seed, data]);
        assert_eq!(ts.latch, [x, y]);
        assert!(!ts.next.contains_key(&dead));
        ts.rearrange(&mut restore);
        assert_eq!(restore.try_forward(unused.lit()), None);
        assert_eq!(restore.try_forward(dead.lit()), None);
        let x_new = restore.forward(x.lit());
        assert_eq!(restore.restore(ts.init(x_new.var()).unwrap()), !seed.lit());
        assert_eq!(restore.restore(ts.next(x_new)), y.lit());
        assert_eq!(restore.restore(ts.next(restore.forward(y.lit()))), next);
    }

    #[test]
    fn justice_keeps_latches_outside_the_property_cone() {
        let mut ts = Transys::new();
        let [live, other] = std::array::from_fn(|_| ts.new_var());
        ts.add_latch(live, None, !live.lit());
        ts.add_latch(other, None, other.lit());
        ts.justice.push(live.lit());
        let mut restore = Restore::new(&ts);
        ts.coi_refine(&mut restore);
        assert_eq!(ts.latch, [live, other]);
    }
}
