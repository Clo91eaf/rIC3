# HWMCC 2025 bit-level safety regression analysis

The baseline is `036f363` and the candidate is `039a6f2`. We froze both
release binaries and the 126-model tuning sample before extending the timeout
to 60 seconds. All runs use the same single-thread IC3 command as the
[initial comparison](README.md). No solver policy was changed for these runs.

## All 330 circuits

In the [60-second run](results/all-60.csv) the candidate solved 185 circuits
and the baseline solved 164. There were 23 gains and two losses. Wall time
summed over all processes, charging 60 seconds per timeout, fell from
11,196.09 s to 9,350.03 s (1.20×). The median per-model ratio was 1.00×.
The 162 cases solved by both showed a 2.86× aggregate speedup, with the
candidate slower on 32 of them. Each binary ran each case once in this
screen. The groups below use the competition's published `ric3` result
and wall time, independently of these local measurements.

| Published result | Cases | Both solved | Only candidate | Only baseline | Both timed out | Candidate slower among both solved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Solved in ≤1 s, tuning sample | 126 | 121 | 5 | 0 | 0 | 21 |
| Solved in >1 to 60 s | 98 | 41 | 17 | 2 | 38 | 11 |
| Solved in >60 s | 50 | 0 | 1 | 0 | 49 | 0 |
| Unsolved by competition ric3 | 56 | 0 | 0 | 0 | 56 | 0 |
| Total | 330 | 162 | 23 | 2 | 143 | 32 |

Outside the tuning sample, solved counts rose from 43 to 59 out of 204
and the aggregate speedup was 1.13×. On the 151 previous double timeouts
at 15 seconds, the baseline solved five and the candidate six at 60 seconds.
Only three were solved by both. These data do not establish a general 10×
speedup. The 143 remaining double timeouts give no comparison of completion
times beyond the limit.

We separately reran all 12 models solved by competition ric3 in more than
60 and at most 120 seconds, using [180 seconds per process](results/hard-180.csv).
The baseline solved none and the candidate solved two, `rocket_1937` (UNSAT,
60.52 s) and `Problem05_label47+token_ring.13.cil-2` (SAT, 116.51 s). Ten
remained double timeouts. The three newly observed SAT cases across the
60- and 180-second runs passed trace simulation on the original circuits.
All definitive results agreed with the published verdicts. We did not
independently certify every UNSAT answer outside the tuning sample.

## How we checked slowdowns

We flagged every baseline solve that turned into a timeout and every solved
case that took at least 20% and 0.5 seconds longer. This screen includes
both the initial 15-second and the new 60-second comparison. A very small
runtime difference on a fast model can have a large ratio. The absolute
threshold keeps those cases out of the follow-up, and the raw tables retain
all measurements.

We ran each flagged model three more times at 60 seconds per invocation,
rotating the order of the baseline, the candidate and the candidate with
`--adaptive false`. The last option preserves the SAT and lifting changes.
We report the median of the three fresh trials, excluding the screening run.
A slowdown counts as reproduced if these medians clear the same thresholds
or if a model solved by the baseline in the median trial times out in at
least two candidate trials. This is an empirical check on a shared host.
Concurrent jobs, including the follow-ups, can affect wall times.

| Circuit | Baseline (s) | Candidate (s) | Adaptive off (s) | Reproduced |
| --- | ---: | ---: | ---: | --- |
| `bakery.3.prop1-func-interl` | 2.94 | 2.42 | 2.87 | no |
| `cal100` | 7.63 | 10.71 | 7.82 | yes |
| `cal122` | 6.86 | 10.29 | 8.27 | yes |
| `cal135` | 12.07 | 14.24 | 10.43 | no |
| `cal86` | 5.48 | 5.94 | 5.04 | no |
| `qspiflash_dualflexpress_divfive-p121` | 43.96 | timeout | 44.42 | yes |
| `qspiflash_dualflexpress_divfive-p133` | 3.38 | 6.92 | 3.07 | yes |
| `qspiflash_qflexpress_divfive-p39` | 0.75 | 2.64 | 0.52 | yes |
| `a19-p13` | 4.50 | 4.61 | 5.61 | no |
| `yosyshq_appnote_123_cv32e40x-p581` | 42.32 | timeout | 35.89 | yes |
| `benchmarks_output_btor2_example_471_miter_miter` | 3.76 | 3.85 | 3.28 | no |

Six of the eleven screened slowdowns met the threshold on recheck.
The [180-second retries of the two lost solves](results/lost-180.csv)
show different behavior. On `p121` the baseline succeeded in 44.46 s and
the candidate still timed out. On `cv32e40x-p581` the candidate timed out
in two of three rechecks and solved the third in 43.53 s. It solved the
180-second retry in 60.37 s versus 41.32 s for the baseline.

## Which decisions matter?

The [profiles](profiles.csv) identify which groups of changes we examined
for the two recurring families. The [raw rechecks](results/recheck.csv)
record every flag. Each manual variant starts with automatic selection disabled and
sets the remaining switches explicitly. The unmodified candidate uses its
default policy. A change in one switch can also change the later search path.

* **Internal signals.** The policy enables internal signals, disables CTG and
  skips `scorr` and `frts`. We separately removed internal signals, restored
  CTG or restored the two preprocessing passes.
* **Abstraction.** The policy enables constraint and transition abstraction
  with dynamic generalization, disables proof obligation dropping and skips
  the same two preprocessing passes. We separately removed both abstractions,
  removed dynamic generalization or restored preprocessing. All three variants
  keep proof obligation dropping disabled.

**CTG.** On `cal100`, restoring CTG alone reduced the median from 10.71 s to
6.75 s. On `cal122` it fell from 10.29 s to 7.17 s. Removing internal
signals alone gave 11.13 s and 10.55 s, respectively. In an untimed
[diagnostic run](results/search-counts.csv), frame solver calls on
`cal100` increased from 14,959 to 22,069. Restoring CTG brought that count
down to 15,785. On `cal122` the corresponding counts were 11,397, 19,248
and 12,618. This supports retaining CTG on at least some input-heavy
systems. These examples do not establish a universal threshold.

**Abstraction.** On `qspiflash_qflexpress_divfive-p39`, dropping both
abstractions reduced the median from 2.64 s to 0.33 s. On the dual-flash
`p133`, the same change only recovered part of the cost. Frame solver calls
fell from 150,209 to 23,446 in the default candidate, but a separate debug
run spent about five seconds between entering a depth-86 witness check and
refinement. Frame counts exclude this SAT instance.

On dual-flash `p121`, the baseline and `--adaptive false` both succeeded
in all three trials. The default candidate and all three individual reversals
timed out each time. The last event in a separate 45-second debug run was a
depth-224 check after about one second. The automatic policy enabled
[local abstraction](../src/ic3/mod.rs#L182), whose
[refinement checks](../src/ic3/localabs.rs#L93) use an unrestricted SAT
call. The 2,000-conflict limit applies only to the separate
[shallow probes](../src/ic3/localabs.rs#L110). These are disabled when
abstraction is active. A timeout in refinement would need an inconclusive
outcome or a fallback to concrete IC3. It cannot justify a safety result.

**Preprocessing.** For `cv32e40x-p581` the candidate skipped both passes.
In a separate [180-second comparison](results/p581.csv) with adaptive
selection off, both passes took 32.70 s, `scorr` alone took 40.82 s,
neither took 71.75 s and `frts` alone timed out. The adaptive configuration
took 69.75 s. Keeping `scorr` looks promising here. This single trial does
not quantify the effect on other large circuits.

## Reproduction

Follow the [build and download instructions](README.md#reproduce) to set
`data`, `base` and `new`. Run from the repository root.

```sh
python3 benchmarks/hwmcc25.py run "$data" "$base" "$new" --suite all \
  --timeout 60 --repeat 1 --jobs 32 --output all-60.csv
python3 benchmarks/hwmcc25.py report all-60.csv --data "$data"
python3 benchmarks/hwmcc25.py run "$data" "$base" "$new" --suite 60-120 \
  --timeout 180 --repeat 1 --jobs 12 --output hard-180.csv
python3 benchmarks/hwmcc25.py run "$data" "$base" "$new" \
  --lost-from benchmarks/results/all-60.csv --timeout 180 --repeat 1 --jobs 2 --output lost-180.csv
python3 -B benchmarks/recheck.py "$data" "$base" "$new" benchmarks/results/all.csv \
  --profiles benchmarks/profiles.csv --jobs 6 --output recheck15.csv
python3 -B benchmarks/recheck.py "$data" "$base" "$new" benchmarks/results/all-60.csv \
  --exclude benchmarks/results/all.csv --profiles benchmarks/profiles.csv \
  --jobs 6 --output recheck60.csv
```

The recheck commands use the archived screening results to select exactly
the same cases. To screen a fresh run, use its CSV in place of the archived
one. By default jobs run separate models. With `--concurrent`, jobs may
also run different configurations of the same model at once. We used this
option for the longer follow-ups as the 60-second results became available.


To inspect a search path outside timed runs, use `RUST_LOG=info` for frame
solver statistics or `RUST_LOG=debug` for local abstraction events. For
example, the following captures the depth of the expensive `p121` query.

```sh
model="$data/bitlevel/safety/2019/wolf/2019C/qspiflash_dualflexpress_divfive-p121.aig"
RUST_LOG=debug timeout 45 "$new" check "$model" --ui false ic3 2>&1 | grep localabs
```
