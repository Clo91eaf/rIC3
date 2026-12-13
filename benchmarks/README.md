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

* [Strategy selection](../src/ic3/mod.rs) uses the fraction of initialized
  registers, the number of constraints, the input width and the register
  support of the property before and after a backward step. These affect
  preprocessing, internal signals, abstraction and how much effort goes
  into blocking counterexamples to generalization (CTGs). On selected large
  circuits the existing contextual bandit chooses the generalization effort
  online. An expensive attempt can trigger a concrete retry.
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
* [Explicit search](../src/ic3/explicit.rs) infers one-hot control and
  candidate data moves. It prioritizes forward and backward frontiers by
  minimum-cost matching, then reconstructs individual transitions.
  Inferred moves and sampled inputs can miss paths. Every proposed trace
  must pass a concrete check, and a miss establishes no safe depth.

### Proving safety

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
