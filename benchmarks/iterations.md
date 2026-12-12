# Full HWMCC 2025 bit-level safety runs

All rows compare a single-thread IC3 release build against `036f363`.
Each pair ran all 330 models once with a 60 s external deadline per process.
The totals include loading and preprocessing. A timeout costs 60 s. Ratios
use the baseline measured alongside each candidate on the shared Xeon host.
Concurrent jobs and other experiments introduce timing noise, especially near
the cutoff. We used the full set to guide subsequent changes, so these are
in-suite comparisons. They cannot establish performance on unseen designs.

| Candidate and raw data | Baseline solved | Candidate solved | Gained | Lost | Both timed out | Baseline seconds | Candidate seconds | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [039a6f2](results/all-60.csv) | 164 | 185 | 23 | 2 | 143 | 11196.09 | 9350.03 | 1.20× |
| [c65dd83](results/all-c65dd83-60.csv) | 167 | 202 | 36 | 1 | 127 | 11009.93 | 8362.40 | 1.32× |
| [799ad7d](results/all-799ad7d-60.csv) | 163 | 211 | 48 | 0 | 119 | 11164.84 | 7791.71 | 1.43× |

## Changes after the initial comparison

* `c65dd83` simulates 64 paths per machine word, resampling inputs that violate
  constraints. It varies the duration of stable inputs and tries pulses.
  It also limits abstract counterexample refinement and defers sequential
  equivalence checking on large systems. The single lost solve was
  `Problem05_label42+token_ring.04.cil-2`, at 59.45 s on the baseline.
* `a1c186a` searches for short paths through mutually exclusive control
  states. It uses minimum-cost matching to prioritize candidate states
  and reconstructs concrete transitions with SAT. See the [level_5
  witness](witnesses/README.md).
* `799ad7d` also probes short unrollings on weakly initialized systems
  where most latch updates copy input bits. It can restrict some input
  words to small values. The candidate found `Problem05_label42` in
  14.25 s. Probes only report a counterexample after checking the full
  trace against the original transition system. Unsuccessful probes
  contribute no lemmas or depth claims.

## Breakdown for 799ad7d

Groups use the published `ric3` times. The 126-model tuning sample is the
first row. The 119 double timeouts alone cost 7140 s, 91.6% of total
candidate time. At this baseline the 10× target allows 1116.48 s for the
entire suite, including at most 18 timeouts even if all solves were free.
The speedup on the 163 common solves was 3.35×. The median ratio across all
330 was 1.09×. These measurements leave the 10× target open.

| Published time | Models | Both solved | New only | Baseline only | Neither | Slower on common solves | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ≤1 s | 126 | 121 | 5 | 0 | 0 | 23 | 13.60× |
| >1 to 60 s | 98 | 42 | 36 | 0 | 20 | 9 | 2.39× |
| >60 s | 50 | 0 | 6 | 0 | 44 | 0 | 1.10× |
| Unsolved | 56 | 0 | 1 | 0 | 55 | 0 | 1.02× |

[Three new trials](results/recheck-799ad7d-60.csv) rotated the baseline,
candidate and candidate with `--adaptive false` for every slowdown of at
least 20% and 0.5 s. Only `p39` met both thresholds again. The smaller
slowdowns on `p229` and `57_miter` also warrant attention. All times below
are medians in seconds, excluding the screening run.

| Model | Baseline | Candidate | Adaptive off |
| --- | ---: | ---: | ---: |
| bakery.3.prop1-func-interl | 2.212 | 2.167 | 2.154 |
| cal90 | 4.787 | 4.310 | 4.829 |
| dblclockfft_butterfly_ck2_r0-p229 | 1.062 | 1.489 | 1.031 |
| qspiflash_qflexpress_divfive-p39 | 0.482 | 1.178 | 0.499 |
| benchmarks_output_btor2_example_57_miter_miter | 3.861 | 4.478 | 3.838 |

## Reproduction

Use the [build instructions and data hashes](README.md), checking out the
corresponding candidate revision for the new binary. Certificate generation
and validation run separately from timing. The checker command uses
Certifaiger `b540f0c`. Retain the logs to distinguish time limits, generation
errors and checker failures.

```sh
python3 -B benchmarks/hwmcc25.py run "$data" "$base" "$new" --suite all \
  --jobs 32 --repeat 1 --timeout 60 --output comparison.csv
python3 -B benchmarks/hwmcc25.py report comparison.csv --data "$data"
python3 -B benchmarks/recheck.py "$data" "$base" "$new" comparison.csv \
  --jobs 5 --timeout 60 --output recheck.csv
python3 -B benchmarks/check_results.py "$data" "$new" "$certifaiger/bin/check" \
  comparison.csv verification --jobs 4
```

## Independent validation of 799ad7d

[All 211 definitive answers](results/certificates-799ad7d.csv) were
regenerated with the same release binary, outside timing. Their model names
and verdicts exactly match the timed results. All 81 counterexamples passed
simulation, including the previously unresolved `level_5`. For 127 of the
130 safety proofs, Certifaiger's default checker completed successfully.
For `cal78`, `494_miter` and `Problem10_label27`, the default Kissat process
was stopped during Transition after separate validation. These three runs
returned exit code 1 and are identified as `valid_abc_9` in the table.
We regenerated the obligations from each original circuit and its proof.
ABC returned UNSAT on all nine obligations for each of the three circuits.
To reproduce this second check in an empty directory, set absolute paths
for the original model, proof and Certifaiger checkout and use Yosys 0.67.

```sh
"$certifaiger/bin/certifaiger" "$model" "$proof" obligations.aig
"$certifaiger/bin/aigsplit" -n obligations.aig split_
for part in Base Closure Decrease Inductive Liveness Reset Safety Stable Transition
do
  yosys-abc -c "read_aiger $part.aig; fraig; sat" | grep '^UNSATISFIABLE' || exit 1
done
```
