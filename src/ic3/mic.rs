use super::IC3;
use crate::{ic3::IC3Config, transys::TransysIf};
use giputils::hash::GHashSet;
use log::trace;
use logicrs::{Lit, LitOrdVec, LitVec, satif::Satif};
use rand::{RngExt, seq::SliceRandom};
use std::time::Instant;

#[derive(Clone, Copy, Debug, Default)]
pub struct DropVarParameter {
    pub limit: usize,
    max: usize,
    level: usize,
}

impl DropVarParameter {
    #[inline]
    pub fn new(limit: usize, max: usize, level: usize) -> Self {
        Self { limit, max, level }
    }

    fn sub_level(self) -> Self {
        Self {
            limit: self.limit,
            max: self.max,
            level: self.level - 1,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum MicType {
    #[allow(unused)]
    NoMic,
    DropVar(DropVarParameter),
}

impl MicType {
    pub fn from_config(cfg: &IC3Config) -> Self {
        let p = if cfg.ctg {
            DropVarParameter {
                limit: cfg.ctg_limit,
                max: cfg.ctg_max,
                level: 1,
            }
        } else {
            DropVarParameter::default()
        };
        MicType::DropVar(p)
    }
}

impl IC3 {
    fn down(
        &mut self,
        frame: usize,
        cube: &mut LitVec,
        keep: &GHashSet<Lit>,
        full: &LitVec,
        constraint: &[LitVec],
        cex: &mut Vec<(LitOrdVec, LitOrdVec)>,
    ) -> Option<LitVec> {
        self.statistic.num_down += 1;
        loop {
            if self.tsctx.cube_subsume_init(cube) {
                return None;
            }
            if !cex.is_empty() {
                let lemma = LitOrdVec::new(cube.clone());
                if cex
                    .iter()
                    .any(|(s, t)| lemma.subsume(t) && !lemma.subsume(s))
                {
                    return None;
                }
            }
            self.statistic.num_down_sat += 1;
            if self
                .blocked(frame, cube)
                .with_act_order(false)
                .with_strengthen()
                .with_constraint(constraint)
                .try_generalize()?
            {
                return Some(self.solvers[frame - 1].inductive_core().unwrap());
            }
            let solver = &mut self.solvers[frame - 1];
            let mut lost_kept = false;
            cube.retain(|&lit| {
                if lost_kept {
                    return false;
                }
                let holds = solver.sat_value(lit) == Some(true);
                if keep.contains(&lit) {
                    lost_kept = !holds;
                    holds
                } else {
                    holds && !solver.flip_to_none(lit.var())
                }
            });
            let mut s = LitVec::new();
            let mut t = LitVec::new();
            for l in full.iter() {
                if let Some(v) = self.solvers[frame - 1].sat_value(*l)
                    && self.solvers[frame - 1].flip_to_none(l.var())
                {
                    s.push(l.not_if(!v));
                }
                if let Some(v) = self.solvers[frame - 1].sat_value(self.tsctx.next(*l)) {
                    t.push(l.not_if(!v));
                }
            }
            cex.push((LitOrdVec::new(s), LitOrdVec::new(t)));
            if lost_kept {
                return None;
            }
        }
    }

    fn ctg_down(
        &mut self,
        frame: usize,
        cube: &mut LitVec,
        keep: &GHashSet<Lit>,
        full: &LitVec,
        parameter: DropVarParameter,
    ) -> Option<LitVec> {
        self.statistic.num_down += 1;
        let mut ctg = 0;
        loop {
            if self.tsctx.cube_subsume_init(cube) {
                return None;
            }
            self.statistic.num_down_sat += 1;
            if self
                .blocked(frame, cube)
                .with_act_order(false)
                .with_strengthen()
                .try_generalize()?
            {
                return Some(self.solvers[frame - 1].inductive_core().unwrap());
            }
            for lit in cube.iter() {
                if keep.contains(lit) && !self.solvers[frame - 1].sat_value(*lit).is_some_and(|v| v)
                {
                    return None;
                }
            }
            let (model, _) = self.get_pred(frame, false);
            if ctg < parameter.max
                && frame > 1
                && !self.tsctx.cube_subsume_init(&model)
                && self.trivial_block(
                    frame - 1,
                    LitOrdVec::new(model.clone()),
                    &[!full.clone()],
                    parameter.sub_level(),
                )
            {
                ctg += 1;
                continue;
            }
            ctg = 0;
            self.frame.with_lits(&model, |pred| {
                let mut lost_kept = false;
                cube.retain(|lit| {
                    let present = pred.has(*lit);
                    lost_kept |= !present && keep.contains(lit);
                    present
                });
                (!lost_kept).then_some(())
            })?;
        }
    }

    // Internal signals can produce long cores with few removable literals.
    // Reconsider the limit at the start of each cube so a change in the
    // success rate can restore exhaustive deletion.
    pub(super) fn mic_failure_limit(&self) -> usize {
        if self.paired_internal
            && self.statistic.num_down >= 32
            && self.statistic.mic_drop.rate().is_some_and(|r| r < 0.2)
        {
            4
        } else {
            usize::MAX
        }
    }

    fn mic_by_drop_var(
        &mut self,
        frame: usize,
        mut cube: LitVec,
        constraint: &[LitVec],
        parameter: DropVarParameter,
    ) -> LitVec {
        let start = Instant::now();
        if parameter.level == 0 {
            self.solvers[frame - 1].set_domain(
                self.tsctx
                    .lits_next(&cube)
                    .iter()
                    .copied()
                    .chain(cube.iter().copied()),
            );
        }
        self.statistic.avg_mic_cube_len += cube.len();
        self.statistic.num_mic += 1;
        let mut cex = Vec::new();
        if self.rng.random_bool(0.2) {
            cube.shuffle(&mut self.rng);
        } else {
            self.activity.sort_by_activity(&mut cube, true);
        }
        if self.cfg.parent_lemma
            && let Some(parent) = self.frame.parent_lemma(&cube, frame)
        {
            self.frame
                .with_lits(&parent, |set| cube.sort_by_key(|x| set.has(*x)));
        }
        let mut keep = GHashSet::new();
        let mut trial = LitVec::new_with_cap(cube.len());
        let limit = self.mic_failure_limit();
        let mut failures = 0;
        let mut i = 0;
        // The current cube is already inductive relative to this frame.
        // Stopping early only forgoes further strengthening.
        while i < cube.len() && failures < limit {
            if keep.contains(&cube[i]) {
                i += 1;
                continue;
            }
            trial.clear();
            trial.extend_from_slice(&cube[..i]);
            trial.extend_from_slice(&cube[i + 1..]);
            let mic = if parameter.level == 0 {
                self.down(frame, &mut trial, &keep, &cube, constraint, &mut cex)
            } else {
                self.ctg_down(frame, &mut trial, &keep, &cube, parameter)
            };
            if let Some(new_cube) = mic {
                failures = 0;
                self.statistic.mic_drop.success();
                // The core can drop even previously retained literals.
                // Keep the trial order and resume at the first untried one.
                self.frame
                    .with_lits(&new_cube, |core| cube.retain(|l| core.has(*l)));
                i = cube
                    .iter()
                    .position(|l| !keep.contains(l))
                    .unwrap_or(cube.len());
                if parameter.level == 0 {
                    self.solvers[frame - 1].unset_domain();
                    self.solvers[frame - 1].set_domain(
                        self.tsctx
                            .lits_next(&cube)
                            .iter()
                            .copied()
                            .chain(cube.iter().copied()),
                    );
                }
            } else {
                failures += 1;
                self.statistic.mic_drop.fail();
                keep.insert(cube[i]);
                i += 1;
            }
        }
        if parameter.level == 0 {
            self.solvers[frame - 1].unset_domain();
        }
        self.activity.bump_cube_activity(&cube);
        self.statistic.block.mic_time += start.elapsed();
        cube
    }

    pub(super) fn mic(
        &mut self,
        frame: usize,
        cube: LitVec,
        constraint: &[LitVec],
        mic_type: MicType,
    ) -> LitVec {
        let mic_olen = cube.len();
        let r = match mic_type {
            MicType::NoMic => cube,
            MicType::DropVar(parameter) => self.mic_by_drop_var(frame, cube, constraint, parameter),
        };
        trace!("mic from {} to {} len", mic_olen, r.len());
        r
    }
}
