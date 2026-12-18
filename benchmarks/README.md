# Single-thread IC3 on HWMCC 2025

[单线程 IC3 的优化方法与回退分析](algorithm.zh-CN.md)

The [bit-level safety track](https://zenodo.org/records/17428464) has 330 circuits.
The development sample takes every row with `config == "ric3"` and
`time_real <= 1` in the published results. This gives 126 models, including
33 SAT and 93 UNSAT. The published times only select models. Both builds
run locally with `ric3 check MODEL --ui false ic3`. The sample favors models
solved quickly by the competition configuration and was used to tune the
heuristics. The full comparison uses all 330 models and a 60 s deadline.

See the [latest full runs](iterations.md) and the [initial regression analysis](regressions.md)
for the longer run, individual losses and follow-up experiments.

The [temporal cone experiment](algorithm.zh-CN.md#从当前目标跨帧追溯所需逻辑门)
compares two ways of expanding an AIG from reset. On four cv32e40x
models at frame 47, demand-driven expansion was 7.19–9.27× faster.
These [construction times](results/clock-demand-build.csv) exclude SAT
loading and solving. The example runs separately from the IC3 benchmark.
In the same example, [encoding multiplexers directly](algorithm.zh-CN.md#sat-变量只留给真正被读取的信号)
reduced SAT variables by 52.8–54.0% and gate clauses by 26.4–27.0% at
frame 47. All four [frame 47 queries](results/clock-mux-sat.csv) still
timed out with both encodings.

The [trigger search](algorithm.zh-CN.md#只固定足以触发比较的输入)
fixes enough input and reset bits to preserve a chosen signal.
It checked [75 branches](results/clock-guard-cubes.csv) across nine
bounded queries without finding a counterexample. On the
[330 shallow checks](results/clock-guard-shallow.csv), all four
positive answers replayed successfully.

The [partial trace experiment](algorithm.zh-CN.md#只在合法前缀内化简后续电路)
looks for an error on any legal prefix. It can propagate input restrictions
learned from a later frame into the remaining circuit. In [12 paired queries](results/clock-trace-free.csv)
with every input free, the sum of mean times fell from 86.80 to 71.49 s.
Six queries remained inconclusive in both modes. The four models still
timing out on the cv32e40x family remain open in the full benchmark.

[Short clock prefixes](algorithm.zh-CN.md#预处理前只展开合法反例需要的逻辑)
now run before preprocessing on selected clocked circuits. They found
counterexamples at frames 13 and 23 for p567 and p767. Both passed
independent replay on the original AIGs. Over [four pairs per model](results/clock-prefix-crossover.csv)
on the 26 previously solved cv32e40x models, total mean time fell from
117.75 to 112.25 s, including a 1.06 s increase on the other 24 models.
The [certificate run](results/clock-prefix-regression.csv) retained all 322 answers.

[Incremental simulation during initialization](algorithm.zh-CN.md#启动期每一拍都要算完整张电路吗)
recomputes gates fed by changed signals while inputs stay fixed.
In [16 paired trials](results/burst-delta-crossover.csv) it was faster on
every trial. The sum of four Flute model means fell from 27.07 to 18.45 s.
All [330 verdicts and 322 certificate hashes](results/burst-delta-regression.csv)
matched the short prefix build. The full 9.25× run predates this change.

The [delayed write experiment](algorithm.zh-CN.md#从归纳失败中找出延迟写入条件)
derives a smaller proof obligation from a failed induction step. On Veer p7,
a shared timeout, [three fresh searches](results/veer-cycle-search.csv)
took 53.425–57.356 s including original-model verification. The third run
exported an AIGER witness that passed [all nine Certifaiger checks](results/veer-cycle-certifaiger.csv)
in a separate verification run.
The [prototype proof and reproduction commands](witnesses/README.md#veer-p7)
remain available as separate examples.

The default adaptive IC3 command now [searches for delayed writes](algorithm.zh-CN.md#默认-ic3-如何发现延迟写入)
directly on AIGER input. It solved Veer p7 in 56.230 s including witness
export. The [independent check](results/delayed-write-certifaiger.csv)
took another 105.603 s. In the [certificate regression](results/delayed-write-regression.csv),
the same witness took 60.485 s to produce under load. This regression
allowed 120 s for the 322 prior solves and Veer p7 and 60 s for the other
seven models. All 322 prior certificate digests matched. Veer p7 timed out in the
latest 24-job full comparison and still costs 60 s in the total.

The [Newton one-step experiment](algorithm.zh-CN.md#把乘法器的进位留在列内)
compares incremental SAT with propagation through recognized multipliers.
It runs separately from the full model checker.

The [guarded comparison](algorithm.zh-CN.md#让一个查询处理两个方向)
now asks one XOR query per bit. Both directions share the conflict budget.
In [two simultaneous pairs with a core swap](results/guarded-xor-cli.csv)
on xepic_a17-p0, mean wall time including witness export fell from
17.91 to 16.78 s. All four proofs matched the verified digest.

The [latest full run](results/all-guarded-xor-60.csv) solved **322 of 330**
models, including all 173 baseline solves. The baseline took 10,726.695 s
and the candidate took 1,147.081 s, a speedup of **9.3513×**. Reaching 10×
requires saving 74.412 s at this baseline time. Eight shared timeouts
cost 480 s per side. See the [comparison and repeats](iterations.md#guarded-xor-comparisons)
and [322 certificate records](results/certificates-guarded-xor.csv).

The [previous full run](results/all-clock-prefix-60.csv) reached **9.25×**
on the same 322 solves. The [earlier profiled build](results/all-profiled-parts-60.csv)
reached **9.31×**. Each ratio uses the baseline from its own run.

[Sharing arithmetic gates across branches](algorithm.zh-CN.md#两个分支能共享多少算术门)
reuses SAT instances when the data paths overlap. In [four isolated pairs](results/partition-pool-cli.csv)
per model, the combined mean for Problem13_label56 and label59 dropped
from 56.29 to 48.94 s relative to the second substitution pass alone.

[A second substitution pass](algorithm.zh-CN.md#代入一次后还剩哪些输入等式)
exposes equalities between inputs that share a definition. In
[eight paired trials](results/partition-alias-cli.csv), it saved a combined
1.82 s per trial on Problem13_label56 and label59. Label23 took 0.034 s
longer on average. The [certificate run](results/partition-alias-regression.csv)
matched all 330 outcomes and all 322 previously checked digests.

The [profiled build](build_profiled.sh) uses counts from the 126 development
models to optimize CaDiCaL. In [three-way comparisons](results/profiled-parts-cross.csv)
on models outside that sample, the generic profiled build saved 2.11%
across 24 models and 7.23% in a separate run of two Problem13 models.
Requiring x86-64-v3 instructions brought no consistent improvement.

[Splitting arithmetic queries](algorithm.zh-CN.md#反向搜索中哪些算术条件需要一起求解)
lets the backward search refute a branch using only one disconnected
component. In [eight trials swapping cores](results/partition-components-cli.csv),
mean time fell by 0.49 s on Problem13_label56 and 0.84 s on label59.
The third model, label23, took 0.045 s longer. The [certificate run](results/partition-components-regression.csv)
matched all 330 outcomes and 322 previously checked digests.

[Replaying traces before IC3 initialization](algorithm.zh-CN.md#反例回放要先建-ic3-帧吗)
lets cycle search and simulation return a checked counterexample without
building the proof engine. Of 48 models meeting the structural filter,
four used an existing search first. The new path solved 42 of the remaining
44 and handed two back to IC3. Across [four trials swapping cores](results/early-trace-cross.csv),
mean total time on those 44 fell from 32.76 to 11.36 s. The [certificate
run](results/early-trace-regression.csv) reproduced every previous digest.

[Keeping repeated SAT cores](algorithm.zh-CN.md#哪些冲突核心可以直接保留)
skips literal deletion if two lemmas in the same frame match the current
inductive core except at one shared position. In the [five-model CLI
comparison](results/clock-repeat-narrow-cli.csv), default median time fell
from 15.22 to 11.92 s on cv32e40x-p144 and from 6.57 to 5.24 s on p568.
Both improved in all eight same-core pairs per model, including proof
output. The rule leaves wide input buses alone after a [slowdown on
veer_axi-p71](results/clock-repeat-wide-cli.csv). The [330-model regression](results/clock-repeat-regression.csv)
retained 320 certificate hashes and the same eight timeouts. Both changed
proofs passed [all nine checks each](results/clock-repeat-checks.csv).
These models were used for tuning. The full run also includes the changes
to pipeline refinement, propagation snapshots and guarded comparisons below.

[Repeated bit comparisons in one time window](algorithm.zh-CN.md#同一窗口中如何复用逐位比较的搜索结果)
now use one preprocessing round and skip target phases in stable search.
On xepic_a17-p0, [shortening preprocessing alone](results/guarded-comparison-rounds.csv)
slowed all six runs. With [both changes](results/guarded-comparison-phases.csv),
the [default CLI](results/guarded-comparison-cli.csv) median fell from
24.17 to 23.62 s. All six same-core pairs improved, as did six more with
proof output enabled. The experiment used the same model for tuning and
timing. The [regression run](results/guarded-comparison-regression.csv)
retained all 322 certificate hashes and the same eight timeouts.

[Projecting after a stalled SAT query](algorithm.zh-CN.md#在两个数据字之间识别停滞的-sat-查询)
reduced the mean time spent on [seven matched branches](results/partition-stall-matched.csv)
of Problem17_label22 from 5.56 to 2.79 s. In the less busy round of the
[extended CLI comparison](results/partition-stall-cli.csv), mean wall time fell
from 97.09 to 95.19 s. This path requires an explicit internal time limit
above 60 s. The [regression run](results/partition-stall-regression.csv)
retained all 322 certificate hashes and the same eight timeouts.

[Sharing propagation across partially matching rows](algorithm.zh-CN.md#把传播快照的边界移进控制行)
reduced the median time on Problem13_label56 from 40.76 to 39.80 s
and on Problem13_label59 from 38.34 to 37.26 s. All
[eight same-core pairs](results/partition-snapshot-direct.csv) improved
without certificate output. With certificates, the
[seven-model comparison](results/partition-snapshot-cross.csv)
improved in 9 of 14 pairs and took 1.66% less time in total.
The [regression run](results/partition-snapshot-regression.csv)
retained all 322 answers and certificate hashes.

[Refining the pipeline trace with simulation](algorithm.zh-CN.md#只为仿真与-sat-取值不一致的信号补定义)
reduced the median time on veer_axi-p62 from 18.45 s to 10.39 s.
All [16 same-core pairs](results/pipeline-refine-cross.csv) improved,
including eight with certificate output. The [certificate regression](results/pipeline-refine-regression.csv)
retained the same 322 answers. The only changed trace passed
[independent replay](results/pipeline-refine-checks.csv) and reaches
the violation at frame 39.

[Stopping after repeated failed literal deletions](algorithm.zh-CN.md#内部信号的引理还值得继续缩短吗)
reduced the sum of median times from 41.26 s to 37.03 s on three models
in a [same-core comparison](results/clock-mic-cross.csv) with the immediately
preceding build. Two models improved and one slowed by 0.23 s.

[Checking address differences one bit at a time](algorithm.zh-CN.md#从低位开始排除地址不相等的情况)
reduced the sum of median times on two models from 24.31 s to 12.83 s.
The checker still verifies the complete induction step. All 16
[same-core pairs](results/address-bit-cross.csv) favored the new version,
including eight with certificate output. In a separate
[330-model regression run](results/address-bit-regression.csv), all 322
certificate digests matched and the same eight models timed out.
This change followed the three-valued simulation run.

[Reusing gate storage after the last read](algorithm.zh-CN.md#一个门的值只存到最后一次读取)
reduced the largest gate-value array from 1,736,064 to 20,096 bytes
across [28 replayed queries](results/partition-live-values.csv).
Replay time fell 24.60%. In [eight same-core pairs](results/partition-live-values-cli.csv)
on Problem17_label22, mean wall time with certificate output went from
119.66 s to 119.12 s. Both builds exceeded the 60 s benchmark deadline
in every run with the extended time limit.

[Projecting a word between two SAT calls](algorithm.zh-CN.md#在两轮-sat-之间投影有界字)
settled 24 of the [25 branches](results/partition-projection-matched.csv)
that reached the first conflict limit. The remaining branch needed the
second SAT call. In [two crossover rounds](results/partition-projection-order-cli.csv)
on Problem17_label22, mean wall time fell from 162.71 s to 157.41 s.
Load varied across rounds and only four of eight same-core pairs
favored the new build. All runs still exceeded 60 s.
The [certificate regression](results/partition-projection-regression.csv)
matched all 322 prior digests after a lower-concurrency rerun.
Problem13_label56 initially reached the 120 s limit and then finished in
38.55 s. Both builds solved it in all [eight additional checks](results/partition-projection-p56.csv).
The eight previous timeouts remained unsolved at 60 s.

[Three-valued simulation](algorithm.zh-CN.md#输入还未知时哪些门已经能求值)
evaluates up to 64 queued states together while inputs are still unknown.
On seven backward closure proofs the full candidate was 11.20% faster than
the [previous full build](results/all-packed-watch-60.csv) in a
[same-core comparison](results/partition-ternary-vs-packed-watch.csv).
[Isolating the simulation change](results/partition-ternary-60.csv) on
the same seven solves reduced the sum of median times by 8.66 s.

[Grouping backward targets by data word](algorithm.zh-CN.md#按数据字合并反向目标)
reduced the sum of the two Problem13 median times from 93.23 s to
90.02 s, using the preceding paired version as the control. It won
seven of eight [same-core comparisons](results/partition-row-merge-60.csv).
All seven [certificate comparisons](results/partition-row-merge-verify.csv)
matched by digest or passed both SAT equivalence checks. These local
experiments measured the grouping change separately.

The [backward target pairing experiment](algorithm.zh-CN.md#让两行共享一次前驱查询)
reduced the sum of median times on the two Problem13 proofs from
102.79 s to 98.23 s. The paired version won all eight same-core
[comparisons](results/partition-row-pair-60.csv). All seven
[backward closure certificates](results/partition-row-pair-verify.csv)
matched or were equivalent to checked proofs. These local repeats
are separate from the full run above.

The [paired trace run](results/all-paired-cone-60.csv) solved **321 of 330**,
including every previous answer. The baseline took 10,733.26 s and the
candidate took 1,307.22 s, an **8.21×** speedup. The gap to 10× was
233.90 s. On cv32e40x-p767, searching the paired circuit reduced
the time from 8.04 s to 5.13 s. See the [full comparison and repeats](iterations.md#searching-for-a-wide-trace-in-the-paired-model).

The [sparse restoration run](results/all-sparse-60.csv) solved **321 of 330**
and retained all 173 baseline answers. The speedup was **8.08×**,
with 10,727.24 s for the baseline and 1,327.29 s for the candidate.
Problem13_label56 finished in 56.05 s. The other 320 solves took 14.58 s
longer in total than in the previous run. The gap to 10× is 254.57 s.
See the [paired measurements and retests](iterations.md#restoring-only-writable-regions).

The [input substitution run](results/all-substitute-60.csv) solved **320 of 330**,
including all 173 baseline answers. Capped time fell from 10,740.90 to
1,316.67 seconds, an **8.16×** speedup. The gap to 10× was 242.575 seconds.
The [two Problem13 models](iterations.md#input-substitution-in-backward-search)
ran faster in separate trials but still timed out in the full run.

The [SAT loop and compaction run](results/all-decision-loop-60.csv) solved **320 of 330**,
including all 173 baseline answers. Capped time fell from 10,746.18 to
1,323.59 seconds, an **8.12×** speedup. The same 320 models finished as
in the previous run, using 35.42 seconds less in total. Ten timeouts cost
600 seconds. The gap to 10× was 248.968 seconds. See the
[measurements and repeats](iterations.md#sat-decisions-and-variable-compaction).
All 320 [certificate hashes](results/certificates-decision-loop.csv)
and [route records](results/routes-decision-loop.csv) matched the previous run.

The [retained initial values run](results/all-retained-60.csv) solved **320 of 330**,
including all 173 baseline answers. Capped wall time fell from 10,746.95
to 1,359.01 seconds, a **7.91×** speedup. The gap to 10× was
284.313 seconds. Three [Flute counterexamples](witnesses/README.md#flute-bgeu-blt-and-srai)
saved 161.58 seconds. The 317 solves in common with the previous candidate
took 23.23 seconds longer. Problem13_label56 returned to a timeout. See
the [build, ablation and repeat results](iterations.md#retained-initial-values).

The [profile-guided run](results/all-sat-pgo-60.csv) solved **318 of 330**
including all 172 baseline answers. Capped wall time fell from 10,765.43
to 1,496.18 seconds, a **7.20×** speedup. The gap to 10× is 419.634 seconds.
The candidate solved one additional model, Problem13_label56, in 58.823 s.
The other 317 solves took 46.00 s longer in total than in the previous run.
All [318 certificates](results/certificates-sat-pgo.csv) matched checked
digests. Problem13_label56 required a separate replay after the batch timed out.
See the [full comparison](iterations.md#shared-backward-search-and-profile-guided-cadical).

The [previous full run](results/all-inplace-mi-60.csv) solved **317 of 330**,
including all 172 baseline answers. The capped total fell from 10,742.22 to
1,451.35 seconds, a **7.40×** speedup. The remaining gap to 10× is 377.130
seconds. The candidate used a static link to mimalloc 3.3.2. This is an
optional build, with a [memory tradeoff](results/allocator-probes.csv).
All [317 regenerated certificates](results/certificates-inplace-mi.csv)
matched the previous verified digests. See the [run details](iterations.md#in-place-closure-with-mimalloc).

With a longer explicit deadline, [sharing conflicts after fixing the control inputs](algorithm.zh-CN.md#按代入控制条件后剩下的函数复用证明)
produced [independently checked proofs](results/partition-cofactor-check.csv)
for Problem13_label56 and Problem13_label59. Both [command-line runs](results/partition-cofactor.csv)
exceeded 60 seconds and remain timeouts in the full comparison.

The subsequent [shared transition query](algorithm.zh-CN.md#反向目标共享同一份转移关系)
keeps one projected transition relation across backward targets and caches
the implications of each guard assignment. Both Problem13 models finished
within 60 seconds in some [targeted trials](results/partition-shared-60.csv).
Other trials timed out. The two [certificate builds](results/partition-shared-cli.csv)
agreed on the proof digest for each model. Both proofs passed
[independent checks](results/partition-shared-check.csv). The 330-model
in-place run predates this change.

The [deferred VSIDS queue](algorithm.zh-CN.md#两拍搜索中哪些工作可以省去)
reduced CPU time by 2.04% on nine paired proofs and 0.85% across the
[26-model recheck](results/gipsat-lazy-confirm.csv). The development build
reproduced all 317 verified certificate digests. The other 13 models
still timed out at 60 seconds. This check did not rerun the baseline.

The [next revision](algorithm.zh-CN.md#只保留反向查询会读取的变量)
reuses input-word propagation, rebuilds the projected formula without
the model reconstruction stack and keeps short inner queries in focused
search. Both Problem13 models finished in all [four 60 s trials](results/partition-action-60.csv)
of the final build, with medians of 51.814 and 51.018 seconds.
The [two proofs](results/partition-action-cli.csv) matched the independently
checked digests above. The other 317 previously checked answers also matched
on regeneration. The [remaining 11 models](results/partition-action-recheck.csv)
timed out. These checks establish 319 verified answers across separate
runs. In the subsequent full run Problem13_label59 timed out.

[Bounded word projection](algorithm.zh-CN.md#把难分支投影到一个有界整数)
retries failed backward searches when an explicit deadline exceeds 60 seconds.
It solved Problem17_label22 in [241.937 seconds](results/partition-ranges-cli.csv)
including the first attempt and certificate output. All [nine certificate
obligations](results/partition-ranges-check.csv) passed. This brings the total
to 320 distinct verified answers across runs with different deadlines.
Problem17_label22 still timed out in the [four-model 60 s recheck](results/partition-ranges-60.csv).
The 60-second count and paired full-suite speedup are unchanged.

The [early switch to intervals](algorithm.zh-CN.md#从位条件的分裂判断何时换用区间)
uses a split in the bit cover of a single bounded word to choose when to retry.
On Problem17_label22 the first attempt stopped after 3 targets instead of 31.
[Two trials with CPU assignments reversed](results/partition-switch-cli.csv)
took 155.813 and 138.906 seconds, a 1.54× speedup over the previous version
by combined wall time. All certificates matched the checked proof.
None of the [eight other models](results/partition-switch-extended.csv)
triggered a retry. This change requires an explicit deadline above 60 seconds.
Problem17_label22 still timed out in the [60 s trials](results/partition-switch-60.csv).

The [profile-guided builds](algorithm.zh-CN.md#按开发样本的执行频率编译)
use only the 126 development models for training. Applying the profile to
Rust reduced aggregate wall time by 0.29% on [26 other models](results/pgo-rust.csv).
One model accounted for more than the entire saving. Applying a separate
profile to CaDiCaL sped up 13 of [14 pairs](results/pgo-sat.csv) on seven
backward closure proofs. Combined wall time fell 6.64%, including certificate
output. On the two Problem13 models, four [60 s measurements](results/pgo-strict.csv)
without certificate output took 183.24 s in total, down from 197.38 s.
The [build hashes](results/pgo-builds.csv) identify the binaries.

The [arithmetic depth run](results/all-depth-60.csv) solved **317 of 330**,
including all 173 baseline answers. Total time fell from 10,749.85 to
1,594.15 seconds, a **6.74×** speedup. The median per-model ratio reached
10.55×. The aggregate still needs a reduction of 519.165 seconds to reach
10×. All 13 previous timeouts remained, at a cost of 780 seconds.

That [certificate replay](results/certificates-depth.csv) reproduced
315 previously checked digests. Certifaiger checked both new proofs.
The [replay logs](results/routes-depth.csv) show both switched to ternary
coverage. See the [paired costs and slowdown checks](iterations.md#ternary-coverage-and-arithmetic-depth).

The earlier [ordered slot run](results/all-slots-60.csv) solved **317 of 330**,
retaining every answer from the previous full run and all 173 baseline
answers. Total time fell from 10,759.14 to 1,630.47 seconds, a **6.60×**
speedup. The gap to 10× was 554.55 seconds. Thirteen timeouts
cost 780 seconds. This run first proved xepic_a12 in 9.54 seconds.

All [317 certificates](results/certificates-slots.csv) were regenerated.
The SHA-256 digests of 316 matched previously checked certificates.
Certifaiger verified the new proof and [six extra circuit variants](results/slots-variants.csv).
See the [reproduction commands](witnesses/README.md#xepic_a12).

The earlier [direct reconstruction run](results/all-direct-60.csv) solved 316 of
330 models, including all 173 solved by `036f363`. Total time fell from
10,728.00 to 1,645.35 seconds, a **6.52×** speedup. Both builds used the
release profile, one thread per model and 24 concurrent jobs. The 14
timeouts cost 840 seconds. The gap to 10× in that run was
572.55 seconds.

The [previous run](results/all-burst-60.csv) solved the same models.
[Four alternating pairs per NTU model](results/direct-recheck.csv) isolate
this round of changes against the preceding working tree. The sum of
per-model medians fell from 48.65 to 25.73 seconds. Host load varied
between full runs, so the full-suite difference includes effects beyond
the changed search.

A subsequent [comparison of local SAT domain traversal](results/domain-vs-direct-60.csv)
used the direct reconstruction build as its baseline. It reduced total time
from 1,682.76 to 1,668.09 seconds with the same 316 answers and certificate
hashes. The [17-model crossover](results/domain-crossover.csv) records four
pairs per model. The 6.52× comparison above uses the original baseline.

Review the timing comparisons and certificate manifest with these commands.

```sh
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-guarded-xor-60.csv \
  --previous benchmarks/results/all-clock-prefix-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-guarded-xor-60.csv \
  benchmarks/results/certificates-guarded-xor.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-clock-prefix-60.csv \
  --previous benchmarks/results/all-partition-pool-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-clock-prefix-60.csv \
  benchmarks/results/certificates-clock-prefix.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-partition-pool-60.csv \
  --previous benchmarks/results/all-profiled-parts-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-partition-pool-60.csv \
  benchmarks/results/certificates-partition-pool.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-profiled-parts-60.csv \
  --previous benchmarks/results/all-early-trace-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-profiled-parts-60.csv \
  benchmarks/results/certificates-profiled-parts.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-early-trace-60.csv \
  --previous benchmarks/results/all-clock-repeat-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-early-trace-60.csv \
  benchmarks/results/certificates-early-trace.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-clock-repeat-60.csv \
  --previous benchmarks/results/all-paired-mic-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-clock-repeat-60.csv \
  benchmarks/results/certificates-clock-repeat.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-paired-mic-60.csv \
  --previous benchmarks/results/all-ternary-batch-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-paired-mic-60.csv \
  benchmarks/results/certificates-paired-mic.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-ternary-batch-60.csv \
  --previous benchmarks/results/all-packed-watch-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-ternary-batch-60.csv \
  benchmarks/results/certificates-ternary-batch.csv
python3 -B benchmarks/routes.py benchmarks/results/all-ternary-batch-60.csv \
  benchmarks/results/certificates-ternary-batch.csv benchmarks/results/routes-ternary-batch.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-packed-watch-60.csv \
  --previous benchmarks/results/all-paired-cone-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-packed-watch-60.csv \
  benchmarks/results/certificates-packed-watch.csv
python3 -B benchmarks/routes.py benchmarks/results/all-packed-watch-60.csv \
  benchmarks/results/certificates-packed-watch.csv benchmarks/results/routes-packed-watch.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-paired-cone-60.csv \
  --previous benchmarks/results/all-sparse-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-paired-cone-60.csv \
  benchmarks/results/certificates-paired-cone.csv
python3 -B benchmarks/routes.py benchmarks/results/all-paired-cone-60.csv \
  benchmarks/results/certificates-paired-cone.csv benchmarks/results/routes-paired-cone.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-sparse-60.csv \
  --previous benchmarks/results/all-substitute-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-sparse-60.csv \
  benchmarks/results/certificates-sparse.csv
python3 -B benchmarks/routes.py benchmarks/results/all-sparse-60.csv \
  benchmarks/results/certificates-sparse.csv benchmarks/results/routes-sparse.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-substitute-60.csv \
  --previous benchmarks/results/all-decision-loop-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-substitute-60.csv \
  benchmarks/results/certificates-substitute.csv
python3 -B benchmarks/routes.py benchmarks/results/all-substitute-60.csv \
  benchmarks/results/certificates-substitute.csv benchmarks/results/routes-substitute.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-decision-loop-60.csv \
  --previous benchmarks/results/all-retained-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-decision-loop-60.csv \
  benchmarks/results/certificates-decision-loop.csv
python3 -B benchmarks/routes.py benchmarks/results/all-decision-loop-60.csv \
  benchmarks/results/certificates-decision-loop.csv benchmarks/results/routes-decision-loop.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-sat-pgo-60.csv \
  --previous benchmarks/results/all-inplace-mi-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-sat-pgo-60.csv \
  benchmarks/results/certificates-sat-pgo.csv
python3 -B benchmarks/routes.py benchmarks/results/all-sat-pgo-60.csv \
  benchmarks/results/certificates-sat-pgo.csv benchmarks/results/routes-sat-pgo.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-inplace-mi-60.csv \
  --previous benchmarks/results/all-depth-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-inplace-mi-60.csv \
  benchmarks/results/certificates-inplace-mi.csv
python3 -B benchmarks/routes.py benchmarks/results/all-inplace-mi-60.csv \
  benchmarks/results/certificates-inplace-mi.csv benchmarks/results/routes-inplace-mi.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-depth-60.csv \
  --previous benchmarks/results/all-slots-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-depth-60.csv \
  benchmarks/results/certificates-depth.csv
python3 -B benchmarks/routes.py benchmarks/results/all-depth-60.csv \
  benchmarks/results/certificates-depth.csv benchmarks/results/routes-depth.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-slots-60.csv \
  --previous benchmarks/results/all-direct-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-slots-60.csv \
  benchmarks/results/certificates-slots.csv
python3 -B benchmarks/routes.py benchmarks/results/all-slots-60.csv \
  benchmarks/results/certificates-slots.csv benchmarks/results/routes-slots.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/all-direct-60.csv \
  --previous benchmarks/results/all-burst-60.csv
python3 -B benchmarks/full_audit.py benchmarks/results/all-direct-60.csv \
  benchmarks/results/certificates-direct.csv
python3 -B benchmarks/hwmcc25.py report benchmarks/results/domain-vs-direct-60.csv \
  --previous benchmarks/results/all-direct-60.csv
```

## Initial measurements

We compared baseline `036f363` with `039a6f2` on a shared dual Xeon Gold
6138 host using Rust 1.95.0 and release builds with LTO. The two suites ran
concurrently, so wall times can vary with load. Each solver ran single-thread IC3.

| Models | Budget per trial | Repetitions | Solved baseline → new | Baseline sum | New sum | Aggregate speedup | Median speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Sample of 126](results/sample.csv) | 60 s | 3 | 120 → 126 | 678.56 s | 63.22 s | 10.73× | 2.04× |
| [All 330](results/all.csv) | 15 s | 1 | 143 → 179 | 3170.86 s | 2606.28 s | 1.22× | 1.00× |

The three sample trials individually gave 10.42×, 10.01× and 10.92×.
The candidate was faster on 107 models and slower on 19. The largest
slowdown by elapsed time was `qspiflash_qflexpress_divfive-p39.aig`
(0.52 s to 1.69 s). Much of the gain came from a few long baseline runs.
For the 120 models both builds solved in all three trials, the aggregate
speedup was 5.52×. Across the full sample the 33 SAT models sped up by
21.90× in aggregate and the 93 UNSAT models by 5.67×.

At 15 seconds the candidate solved every model the baseline solved and
36 additional ones. Both timed out on 151 models, which account for 2265 s
in each sum. On the 204 models outside the sample, solved counts rose from
27 to 53 and the aggregate speedup was 1.12×. The sample result should not
be extrapolated to the whole track or to the parallel portfolio.

Recompute the summary from the checked-in timings without downloading models.

```sh
python3 benchmarks/hwmcc25.py report benchmarks/results/sample.csv
python3 benchmarks/hwmcc25.py report benchmarks/results/all.csv
```

## Check stability across full runs

The following command audits each run against the same manifest and its
certificate table. It prints speedups against each run's paired baseline
in revision order, with separate rows for the original 126 models and
the remaining 204 and the 106 hard models.

```sh
python3 benchmarks/history.py 6fb0d71 3874d11 2bd6b4b 9c4ad72 df30dc6
python3 benchmarks/history.py eb74706 9ff1cb2 86c0edb --by-source
python3 benchmarks/history.py paired-mic clock-repeat early-trace profiled-parts partition-pool clock-prefix guarded-xor --by-source
```

Use `--by-source` to compare the eight source directories across years.
Each model contributes once to its source, including all timeouts.
Models in the same directory may share circuits or properties.

The [106 hard models](results/hard-models.txt) took official rIC3 over
60 seconds to solve or remained unresolved. This group is a subset of
the 204 models outside the sample. Add `--data "$data"` after downloading
the competition CSV below to verify the list against that file.
The columns count distinct models solved in all, some or none of the runs.
Any loss means a paired baseline answered within the deadline and that
candidate timed out. Always slower counts every positive time difference
that persisted across all runs. Always flagged uses the threshold in
`recheck.py` in each run. TO costs 60 seconds. These are successive code
revisions on the same inputs. Use the alternating repeats linked in
[iterations.md](iterations.md) for comparisons at fixed revisions.

## Reproduce

From the repository root, build both revisions with the same Rust toolchain
and Cargo release profile. The following uses the repository's Nix environment.

```sh
work=$(mktemp -d)
git worktree add --detach "$work/baseline" 036f363e3b8c6d023ffe209bad01273c16c22693
(
  cd "$work/baseline" &&
  git submodule update --init --recursive &&
  nix develop --command cargo build --locked --release
)
git submodule update --init --recursive
nix develop --command cargo build --locked --release
base="$work/baseline/target/release/ric3"
new="$PWD/target/release/ric3"
data="$work/data"
mkdir -p "$data"
(
  set -e
  cd "$data"
  for file in hwmcc25-bitlevel-safety.csv hwmcc25-benchmarks-bitlevel-safety.tar.gz
  do
    curl -fL "https://zenodo.org/api/records/17428464/files/$file/content" -o "$file"
  done
  sha256sum -c <<'SUMS'
ec80c62424b231bb4dd9505362c9a62519eaeb8ba4bc6357e105af1182525d4e  hwmcc25-bitlevel-safety.csv
0b82c67999552f1848bf4880ae0cdb34a1b5237941088af73f29c307276c7c4e  hwmcc25-benchmarks-bitlevel-safety.tar.gz
SUMS
  tar xzf hwmcc25-benchmarks-bitlevel-safety.tar.gz
)
python3 benchmarks/hwmcc25.py run "$data" "$base" "$new" --suite all \
  --jobs 32 --timeout 60 --repeat 1 --output "$work/all-60.csv"
python3 benchmarks/hwmcc25.py report "$work/all-60.csv" --data "$data"
```

For the in-place run on Linux, use Rust 1.95.0 and the release profile with
LTO. Keep the regular baseline build above. Set `mi_lib` to the directory
containing mimalloc 3.3.2's `libmimalloc.a` built with standard allocator
overrides. Run from the repository root in the build environment. Check
that all four symbols are defined by the candidate before timing it.

```sh
cargo rustc --locked --release --bin ric3 -- -L "native=$mi_lib" -l static=mimalloc
cp target/release/ric3 "$work/ric3-mi"
nm -D "$work/ric3-mi" | grep -E ' T (malloc|calloc|realloc|free)$'
taskset -c 0-39 python3 -B benchmarks/hwmcc25.py run "$data" "$base" "$work/ric3-mi" \
  --suite all --jobs 24 --timeout 60 --repeat 1 --output "$work/all-inplace-mi-60.csv"
```

For the early trace run, keep the same baseline and use Rust
1.99.1 for the candidate with the same static allocator as above.

```sh
CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_INCREMENTAL=false \
  cargo rustc --locked --release --bin ric3 -- -L "native=$mi_lib" -l static=mimalloc
cp "${CARGO_TARGET_DIR:-target}/release/ric3" "$work/ric3-early-trace"
taskset -c 0-39 python3 -B benchmarks/hwmcc25.py run "$data" "$base" "$work/ric3-early-trace" \
  --suite all --jobs 24 --timeout 60 --repeat 1 --output "$work/all-early-trace-60.csv"
```

For the profiled component build on x86-64 Linux, use the same Rust and
allocator settings with Clang 21.1.8. The [build script](build_profiled.sh)
uses a separate Cargo target directory. To reuse the CaDiCaL counts,
set `sat_profile` to the LLVM profile whose SHA-256 appears in the
[build records](results/profiled-parts-builds.csv).

```sh
MI_LIB="$mi_lib" bash benchmarks/build_profiled.sh "$work/profiled" --profile "$sat_profile"
"$work/profiled/ric3" --version
taskset -c 0-39 python3 -B benchmarks/hwmcc25.py run "$data" "$base" "$work/profiled/ric3" \
  --suite all --jobs 24 --timeout 60 --repeat 1 --output "$work/all-profiled-parts-60.csv"
```

To train from source, set `clang_profdata` to the matching LLVM
`llvm-profdata` binary. This collects new counts from the 126 development
models. The script prints the profile path and the hashes of both outputs.
Counts and timings can change with the solver revision and toolchain.

```sh
MI_LIB="$mi_lib" LLVM_PROFDATA="$clang_profdata" \
  bash benchmarks/build_profiled.sh "$work/retrained" --train "$data"
```

Both [script builds](results/profiled-parts-rebuild.csv) reproduced the
timed build's 330 outcomes and 322 certificate hashes. The executables
have different hashes. CaDiCaL embeds its compiler flags, including the
profile path. Only the row labelled `timed` was used for the 9.31× result.

Use `--suite remaining` to run only the 204 models outside the sample.
The runner uses only the Python standard library. Each job alternates which
binary runs first across models and trials. Jobs run independent models in
parallel. Wall time includes startup, parsing, preprocessing and solving.
An external timeout costs the full budget. Errors, unknown answers and
inconsistent verdicts abort the comparison. Each available SAT or UNSAT
answer from the official CSV must agree with the local result. An empty
`expected` field means the CSV supplied no definitive answer.

For each binary, sum the median times per model, including timeouts.
Divide the baseline sum by the candidate sum for aggregate speedup.
The median of individual ratios gives each circuit equal weight.
A model counts as solved only if the binary finishes every repetition.

### Repeat selected comparisons

Run these separately after timing. The first command checks every slowdown
against the baseline, including an extra run with adaptive selection off.
The second alternates just the two binaries on specific paths. The result
CSV supplies the manifest and known verdicts. Both binaries can be replaced
to compare adjacent revisions. A timeout on both sides of the first run
still permits a comparison. All later definitive answers must agree.

```sh
python3 benchmarks/recheck.py "$data" "$base" "$new" "$work/all-60.csv" \
  --all-slower --jobs 5 --output "$work/slower.csv"
python3 benchmarks/recheck.py "$data" "$base" "$new" "$work/all-60.csv" \
  --pair-only --repeat 3 --jobs 2 --output "$work/pairs.csv" \
  --model 2024/yosyshq/appnote_123/veer_axi/yosyshq_appnote_123_veer_axi-p73.aig \
  --model 2024/yosyshq/appnote_123/cv32e40x/yosyshq_appnote_123_cv32e40x-p743.aig
```

Keep the original full-run times for scoring. Repeat medians only describe
the stability of the selected comparisons.

## Engine changes

The default unbounded single-property run uses one solver thread. It chooses
strategies from the circuit structure and progress of the search. The engine
never reads the benchmark names, the results table or the stored witnesses.
The [full comparisons](iterations.md) measure the combined effect of the
changes. They do not isolate the contribution of each algorithm.

### IC3 search

* [Strategy selection](../src/ic3/policy.rs) uses the fraction of initialized
  registers, the number of constraints, the input width and the register
  support of the property before and after a backward step. These affect
  preprocessing, internal signals, abstraction and how much effort goes
  into blocking counterexamples to generalization (CTGs). On selected large
  circuits the existing contextual bandit chooses the generalization effort
  online. An expensive attempt can trigger a concrete retry.
* The [search plan](../src/ic3/search.rs) schedules optional checks before
  the first frame is blocked, during blocking and after each safe depth.
  The frame loop keeps the plan across concrete restarts. A failed probe
  cannot advance the safe prefix.
* [Evidence](../src/ic3/evidence.rs) records one successful search and
  determines its verdict and certificate. The [clock checker](../src/ic3/clock.rs)
  accepts either a state predicate or a set of forbidden cubes. Both must
  pass the initial, intermediate safety and two-step closure checks.
* [Blocking](../src/ic3/block.rs) and [literal deletion](../src/ic3/solver.rs)
  use SAT restart budgets. An interrupted attempt to drop a literal keeps
  that literal. An interrupted attempt to move a lemma leaves the lemma in
  its frame.
* [Propagation](../src/ic3/propagate.rs) caches the predecessor that stopped
  a push on small circuits. A new clause invalidates the cache unless a
  known value in the predecessor satisfies it. Only a successful induction
  check advances a lemma.

### Finding counterexamples

* [Simulation](../src/ic3/sim.rs) evaluates 64 trajectories in a machine
  word. It resamples illegal inputs and tries pulses and stable periods.
  For a long shift register feeding the property, it mutates free initial
  bits to extend a run of high values at the driver.
* [Bounded search](../src/ic3/localabs.rs) can build a different backward
  cone for each time frame. [Relational search](../src/ic3/guided.rs)
  propagates partial input words or finds a legal continuation in a
  rolling two-frame window.
* [Symbolic suffix search](../src/ic3/guided/burst.rs) simulates a long
  initialization sequence, then solves jointly for unknown initial bits
  that may have survived it and inputs in a short window. For a property
  that depends only on state, it tries the first possible error before
  imposing constraints on later frames. The candidate must replay from
  the initial state through the error on the complete transition relation.
* [Explicit search](../src/ic3/explicit.rs) infers one-hot control and
  candidate data moves. It closes over control moves for each data pattern
  and queues changes to the data. When the next-state functions permute
  the inputs, the next state determines the current input. The final
  input comes from the sampled goal. Every expanded trace must pass a
  complete replay on the original relation. A miss establishes no safe depth.

### Proving safety

* [Ordered transaction slots](../src/ic3/induction/slots.rs) use shared
  update logic to identify a pool and its outstanding count. The
  [projection](../src/transys/project.rs) learns a single table of possible
  control states for all slots. The solver checks this predicate against
  the original transition relation before using it for three-step induction.

* [Register correspondence](../src/ic3/group.rs) refines simulated equality
  classes with SAT counterexamples. [Reset analysis](../src/ic3/reset.rs)
  checks guarded equalities after initialization. [Bounds](../src/ic3/bounds.rs)
  adds candidate comparisons and conserved sums to the induction hypothesis.
* [Synchronized controllers](../src/ic3/cofactor/ring.rs) use phase-specific
  register relations and sampled inputs. The [phase analysis](../src/ic3/cofactor/ring/history.rs)
  removes disabled logic, then replays SAT counterexamples to reject false
  matches. A [decision diagram](../src/ic3/cofactor/ring/history/shared.rs)
  can establish equivalence over a shared bus when SAT runs out of conflicts.
  [Bounded return](../src/ic3/cofactor/cut.rs)
  allows different schedules between synchronization points and checks
  safety on every intermediate step. A permanent exit from reset disables
  the latter heuristic.
* [Explicit closure](../src/ic3/explicit/closure.rs) converts an explored
  state set into shared Boolean decisions. It verifies inclusion of the
  initial states, exclusion of bad states and closure under the original
  transition relation. A missing transition can invalidate the candidate.

For a diagnostic run use `ic3 --adaptive false`. This turns off strategy
selection and the optional probes. It retains the SAT allocation changes
and AIGER witness fixes. Use the separate `036f363` binary for baseline
measurements.

To measure these strategies together, run the same executable twice.
The first column of results uses `--adaptive false`. The second uses
the default settings. The order alternates across models and trials.
The CSV records the diagnostic flags in `base_flags`. The full audit
rejects these rows for comparisons against `036f363`.

```sh
python3 benchmarks/hwmcc25.py run "$data" "$new" "$new" --compare-adaptive \
  --suite all --timeout 60 --repeat 1 --jobs 32 --output adaptive.csv
python3 benchmarks/hwmcc25.py report adaptive.csv --data "$data"
```

## Certificate validation

Generate a certificate outside the timed runs and check it against the
original circuit with [Certifaiger](https://github.com/Froleyks/certifaiger/tree/b540f0c595f07fc4e66c2f7e12de9ad97ce56888).
With its `bin` directory on the path, a single check looks like this.

```sh
model="$data/bitlevel/safety/2019/goel/industry/cal14/cal14.aig"
"$new" check "$model" --ui false --cert "$work/witness" ic3
SEQUENTIAL=true check "$model" "$work/witness"
```

All 126 sample certificates passed independent checks. We also replayed the
22 additional traces from the full run, covering all 55 SAT results there.
For `cal78`, the default Kissat check of the transition relation was stopped
because it was slow. We regenerated the nine Certifaiger obligations and
proved eight UNSAT with Kissat and the remaining one with
`yosys-abc -c 'read_aiger Transition.aig; fraig; sat'`.

## Comparing successive candidates

Full runs on Linux take an advisory lock on the published results CSV
before opening the output file. Keep the same data directory to serialize
full runs on a shared machine. Individual diagnostic runs can still add
load. Compare two single-trial runs with the same timeout and model list
to find losses hidden by a paired baseline timeout.

```sh
python3 benchmarks/hwmcc25.py report benchmarks/results/all-d2bb893-60.csv \
  --previous benchmarks/results/all-12a5954-60.csv
```

This comparison reports six gains and one loss. Both binaries timed out
on `exit.3.prop1-back-serstep` in the later run, so the baseline-only
column misses it. Repeat flagged models before attributing a change to
the search strategy.

## Checking large safety witnesses

`check_split.py` is an alternative checker for slow combinational queries.
It runs Certifaiger and requires its complete set of nine safety obligations.
Kissat checks the CNF from `aigtocnf --no-pg`. If the proof contains a
two-stage reset, the script looks up a split variable for Inductive and
Transition. It requires UNSAT with each polarity of that variable. The
choice of variable affects only runtime. Without a mapping it checks the
whole formula. If `YOSYS_ABC` is set, ABC checks the entire Transition
output against zero with `&cec -m`. SAT witnesses use Certifaiger's
regular replay path.

For large AIGER witnesses such as the two-step RERS proofs, build
`cargo build --release --locked --example check_transition` and export
`TRANSITION_CHECK="$PWD/target/release/examples/check_transition"`.
This optional checker uses the model and witness to suggest matching gates.
It checks local truth tables over at most six independent inputs, simplifies
repeated XOR operands and rebuilds the gate table using verified equalities.
If the output has not reduced to a constant, the checker encodes the
remaining cone in CNF and asks CaDiCaL whether that output can be true.
Only a constant zero output of the actual Certifaiger Transition obligation
or an UNSAT answer passes. Any other result exits with code 2 and falls
back to the usual ABC or SAT check. No other obligation is skipped.

For history registers with a shared shift enable, build
`cargo build --release --locked --example check_induction` and set
`INDUCTIVE_CHECK="$PWD/target/release/examples/check_induction"` in the
environment of `check_split.py`. This checker only reads Certifaiger's
Inductive output. It walks the top conjunction looking for pairs of clauses
that imply an equality between a primary input and a signal. It splits on
both values of the most widely shared internal gate in those signals and
requires the chosen value to match the actual gate. Each case evaluates
all right sides before replacing any input, preserving every satisfying
assignment. Both cases must reduce to zero or be proved UNSAT by CaDiCaL.
An inconclusive result falls back to the original check. The other eight
obligations are unchanged.

The same `check_induction` executable also checks large reachable sets on
interleaved circuits. It reads only the Inductive AIG. It matches the two
membership circuits under a variable renaming and temporarily replaces
their outputs by independent inputs. CaDiCaL checks that a violation
requires a current member, a live successor, and exactly one selected
action. It also checks that a good successor belonging to the set rules
out a violation. The checker expands the current membership circuit into
complete states and evaluates the next-state expressions forced by the
obligation for all actions. It checks both membership and the remaining
safety condition on each live successor. It rejects incomplete assignments
and falls back if any required implication or gate match fails.
For `pgm_protocol.8.prop6-func-interl`, enable both `TRANSITION_CHECK`
and `INDUCTIVE_CHECK` as described above. Allow several minutes for this
independent enumeration, outside the benchmark timer.

For two banks of initialized controller bits, set `SPLIT_PHASES=1` to
partition Inductive using the first bank. The checker requires UNSAT for
each selected bit set individually and for all selected bits clear. These
cases cover every assignment even when several bits can be set at once.

```sh
export CERTIFAIGER_BIN="$(dirname "$(command -v certifaiger)")"
export YOSYS_ABC="$(command -v yosys-abc)"
benchmarks/check_split.py "$model" "$work/witness"
```

For especially large arithmetic cones, [the miter 95 example](witnesses/README.md)
shows how to factor a single phase case. Every proposed substitution and
signal equivalence is itself a proof obligation. The decomposition tests
run with `python3 -B benchmarks/test_check_factors.py`.

The checker is also accepted as the third positional argument of
`check_results.py`. The label `valid_split_9` in certificate audits
records successful checks of all nine obligations with this procedure.

## Offline checks and sensitivity by benchmark source

For any complete run with a certificate manifest, pass the paired results
and matching manifest to the audit. For example, run this at the repository
root without downloading the circuits.

```sh
python3 -B benchmarks/full_audit.py \
  benchmarks/results/all-71d7ff9-60.csv \
  benchmarks/results/certificates-71d7ff9.csv
```

The audit checks the 330 names and expected answers against the original
60 s run, validates verdicts and timeout charges, and checks the one-to-one
mapping between candidate solves and certificate records. It validates the
format of each SHA-256 digest. To check the actual witness, regenerate it
and run the verification procedure above.

Each source is the second component of the model path. The `slower`
column counts common solves that took longer. The `flagged` column counts
losses and common solves that took at least 20% and 0.5 s longer.
The last column recomputes the overall ratio excluding that source.
This measures dependence on the mix of circuits in the suite. The same
circuits informed development, so it cannot estimate performance on
unseen benchmarks.

## Comparing results by search path

`check_results.py` retains the solver's informational messages during
certificate generation. The timed run uses its own logging settings.
To extract a table from a directory of certificate replays and print
the corresponding wall times, run

```sh
python3 -B benchmarks/routes.py "$paired_csv" "$certificate_manifest" \
  "$routes_csv" --logs "$certificate_directory"
```

Omit `--logs` to read an existing table. Extraction checks the replay's
verdict and the digest of its proof or counterexample against the audited
result. A timeout in the timed run still costs 60 s even when the replay
solves it. The report uses the diagnostic message from the replay and
the entire process time from the paired run. It cannot show how long an
individual algorithm took or whether the faster run used the same path.
Several searches share one completion message. For instance, trace search
includes explicit exploration, cycle search and simulation. A run without
a recognized completion message is unclassified.
