# Checked bit-level safety witnesses

The HWMCC 2025 bit-level safety results distributed with the benchmarks list
seven `none` entries and one `unknown` for
`2025/ntu/sat/xsokoban/level_5.aig`. The file [level_5.cex.gz](level_5.cex.gz)
contains a counterexample to property 0 at depth 959. IC3 found it using a
bidirectional search over candidate transitions inferred from the constraints.
The solver does not read this file or any published result.

To check independently, set `data` as in the [benchmark instructions](../README.md)
and `checker` to the root of a built
[Certifaiger checkout](https://github.com/Froleyks/certifaiger/tree/b540f0c595f07fc4e66c2f7e12de9ad97ce56888).
Run from the rIC3 repository root.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_5.aig"
tmp=$(mktemp -d)
gzip -dc benchmarks/witnesses/level_5.cex.gz > "$tmp/level_5.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_5.cex"
```

The checker reported `Trace simulation passed` and `valid witness`.
A fresh search can find a different valid path.

```sh
target/release/ric3 check "$model" --ui false --cert "$tmp/new.cex" ic3
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/new.cex"
```

## Level 10

The distributed competition table lists seven `none` results and one
`unknown` for this model. The [level 10 witness](level_10.cex.gz)
from `25ee8fd` reaches property 0 at depth 6,447. The search first
prunes its forward frontier using projections from the goal and then
guides reverse search toward a reachable state with many possible moves.
Certifaiger verified the full input sequence on the original model.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_10.aig"
gzip -dc benchmarks/witnesses/level_10.cex.gz > "$tmp/level_10.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_10.cex"
```

## Level 16

The [level 16 witness](level_16.cex.gz) reaches property 0 at depth 2,712.
The search in `be8d97c` used overlapping projections to estimate which
data moves could connect the two frontiers. The full control path and
its inputs were then recovered and checked against the original circuit.
With the environment and temporary directory above, replay it using

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_16.aig"
gzip -dc benchmarks/witnesses/level_16.cex.gz > "$tmp/level_16.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_16.cex"
```

## Level 20

The [level 20 witness](level_20.cex.gz) reaches property 0 at depth 3,056.
The destination initially holds five of the 18 set bits. The search
temporarily transfers four out, then sends 17 back in. The two schedules
share every crossing. The solver restores control transitions and obtains
concrete inputs from the original circuit. Certifaiger independently
replayed this trace, including all 11,669 constraints.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_20.aig"
gzip -dc benchmarks/witnesses/level_20.cex.gz > "$tmp/level_20.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_20.cex"
```

## Level 27

The [level 27 witness](level_27.cex.gz) reaches property 0 at depth 2,868.
Every initially set bit has to cross the same bridge. A short forward
search collected reachable arrangements before the first crossing.
The reverse search met one of these arrangements and recovered its prefix.
The input trace passed independent replay with Certifaiger.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_27.aig"
gzip -dc benchmarks/witnesses/level_27.cex.gz > "$tmp/level_27.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_27.cex"
```

## Level 48

The [level 48 witness](level_48.cex.gz) reaches property 0 at depth 1,213.
Removing one edge separates the data movement graph into two components.
The search generated two local schedules, then tracked both schedule
positions and the control state to find an executable interleaving.
Certifaiger replayed the resulting input sequence on the original model.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_48.aig"
gzip -dc benchmarks/witnesses/level_48.cex.gz > "$tmp/level_48.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_48.cex"
```

## Level 66

The [level 66 witness](level_66.cex.gz) reaches property 0 at depth 5,702.
A backward search first opened a path to the bridge and then transferred
11 set bits. On the receiving side the search met a forward path before
its first crossing. Certifaiger replayed the complete trace after decompression.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_66.aig"
gzip -dc benchmarks/witnesses/level_66.cex.gz > "$tmp/level_66.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_66.cex"
```

## Level 73

The published table has no definitive answer for `level_73` either.
[This witness](level_73.cex.gz) reaches property 0 at depth 5,375.
The search groups control positions that are reachable with unchanged
data. It expands a meeting of the two frontiers into individual steps,
then obtains input assignments using the original transition relation.
Certifaiger independently replayed the resulting trace.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_73.aig"
gzip -dc benchmarks/witnesses/level_73.cex.gz > "$tmp/level_73.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_73.cex"
```

## Level 90

The [level 90 witness](level_90.cex.gz) reaches property 0 at depth 3,028.
The search first explored predecessors of candidate error states. A forward
search then aimed for a data configuration reached in reverse. Each search
can move one set bit several times while holding the others fixed. The
solver restores every intermediate transition when joining the paths.
Certifaiger replayed the trace against the original 16,728 constraints.

```sh
model="$data/bitlevel/safety/2025/ntu/sat/xsokoban/level_90.aig"
gzip -dc benchmarks/witnesses/level_90.cex.gz > "$tmp/level_90.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/level_90.cex"
```

## GCD with two controller schedules

For `2024/hkust/seq/gcd_2_4/gcd_bit_width_large.aig`, the competition
table has seven `none` results and one `unknown`. The [proof](gcd_2_4.proof.gz)
certifies that the outputs agree whenever both are valid. SAT established
a return to a synchronization point within four steps. The invariant
records up to three earlier states and inputs to justify intermediate
states. Certifaiger checked all nine obligations.

```sh
model="$data/bitlevel/safety/2024/hkust/seq/gcd_2_4/gcd_bit_width_large.aig"
gzip -dc benchmarks/witnesses/gcd_2_4.proof.gz > "$tmp/gcd_2_4.proof"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/gcd_2_4.proof"
```

## Initial-output miter 95

The competition CSV records seven `none` results and one `unknown` for
`2025/hkust/benchmarks_initial_output_btor2_example_95_miter_miter.aig`.
The [safety witness](initial_miter_95.proof.gz) comes from `4d251b1`.
Its SHA-256 after decompression is
`0d3569da7c3d6d5c1b2042bf72baef5a54bfd849bb79071ca4957d2ab3cac463`.

The engine checks a cycle of 46 controller phases. It records only the
state and inputs needed by later phases. When a bounded SAT check stalls
on two arithmetic expressions, it looks for selectors driving a common
data bus. The decision diagram compares both expressions for every
assignment to the selectors and data bits.

The independent check uses Certifaiger, Kissat and ABC. One induction
case is difficult for direct SAT. The [hints](initial_miter_95.hints.json.gz)
suggest substitutions and pairs of signals in the checking circuit.
Kissat must prove that the original case implies all substitutions.
ABC checks equality of two selector pairs, uses its own BDD implementation
to check three output pairs over 34 unrestricted variables, then checks
the remaining logic. The other cases still require individual UNSAT checks.
The hints are inputs to the checker only. Their numbering depends on the
witness and the Certifaiger version.

```sh
model="$data/bitlevel/safety/2025/hkust/benchmarks_initial_output_btor2_example_95_miter_miter.aig"
gzip -dc benchmarks/witnesses/initial_miter_95.proof.gz > "$tmp/miter95.proof"
export CERTIFAIGER_BIN="$checker/bin"
export YOSYS_ABC="$(command -v yosys-abc)"
SPLIT_PHASES=1 INDUCTION_HINTS=benchmarks/witnesses/initial_miter_95.hints.json.gz \
    python3 -B benchmarks/check_split.py "$model" "$tmp/miter95.proof"
```

For the initial-output miter 82 witness generated by the same release,
[these hints](initial_miter_82.hints.json.gz) use only the substitution
step and a check of the residual logic with ABC. For other witnesses,
omit `INDUCTION_HINTS`.

## Two modular arithmetic proofs

The [geometric sum witness](geo2-ll2.proof.gz) is from the release of
`042694b`. The [shift-and-add witness](prodbin-ll.proof.gz) matches the release of
`c40b9b5`. Both are ordinary AIGER proofs. Checking their
inductive steps by bit blasting alone can be expensive.

With `CHECK_PRODUCTS=1`, [check_product.py](../check_product.py) reads
only the combinational induction obligation generated by Certifaiger.
For a conjunction of 64 bit comparisons it subtracts the two 64-bit
words modulo 2^64. A zero difference is equivalent to equality. It
substitutes AND gates in reverse topological order using Boolean
idempotence and expands complemented signals as one minus the signal.
Every coefficient must match before it adds an implication to the
obligation. Input order suggests candidate words, so a different order
can miss an optimization. The checker never takes coefficients or gate
numbers from the solver.

* For the geometric sum, `1 - x + z*(x-y)` vanishes at `x=y=1` and
  at `y=sign_extend(z), x=y+1`.
* For the accumulator, `z+xy=ab` holds at entry with zero accumulator
  and sign-extended operands. It survives a logical right shift of y,
  a left shift of x and an addition of x to z when y is odd. At y=0
  it implies the exit test `z=ab`.

This adds the small Python algebra implementation to the trusted checker
when enabled. All nine obligations still require an UNSAT result.
The following commands use Kissat for all nine.

```sh
export CERTIFAIGER_BIN="$checker/bin"
unset YOSYS_ABC SPLIT_PHASES INDUCTION_HINTS
s="$data/bitlevel/safety/2025/sosylab"
gzip -dc benchmarks/witnesses/geo2-ll2.proof.gz > "$tmp/geo.proof"
CHECK_PRODUCTS=1 python3 -B benchmarks/check_split.py \
    "$s/safety-rel/nla-digbench-scaling/geo2-ll2_unwindbound1.aig" "$tmp/geo.proof"
gzip -dc benchmarks/witnesses/prodbin-ll.proof.gz > "$tmp/prodbin.proof"
CHECK_PRODUCTS=1 python3 -B benchmarks/check_split.py \
    "$s/safety-func/nla-digbench-scaling/prodbin-ll_unwindbound50.aig" "$tmp/prodbin.proof"
```

As negative controls, changing the geometric sum proof's bad literal
from 61767 to 712 produced a satisfiable induction obligation. Changing
the accumulator proof's bad literal from 75189 to 712 failed the base
case. Neither corrupted proof was accepted.

## Mirrored input registers

The [mul1 witness](mul1.proof.gz) strengthens the property with 64
register equalities and a condition that excludes a bad successor.
With two equal banks of input registers, the two copies of the datapath
can share logic. The proof still has to show equality of the next banks
and cover the case where one output bank holds its value.

The independent checker extracts potential equalities from pairs of
clauses in the induction miter. Kissat checks that any satisfying
assignment would respect all 322 substitutions. The checker then
substitutes them and enumerates all eight valuations of three inputs
to that miter. The numbers below are AIGER literals, specific to this
certificate and Certifaiger version. Other inputs remain unrestricted.
Changing the output literal 91017 to 138 in the proof makes an
induction case satisfiable and the check fails.

```sh
model="$data/bitlevel/safety/2019/goel/industry/mul1/mul1.aig"
gzip -dc benchmarks/witnesses/mul1.proof.gz > "$tmp/mul1.proof"
CERTIFAIGER_BIN="$checker/bin" YOSYS_ABC="$(command -v yosys-abc)" \
    SPLIT_CONTROLS=2,4,134 python3 -B benchmarks/check_split.py "$model" "$tmp/mul1.proof"
```

## Guarded word equalities

The [fermat1-ll proof](fermat1-ll.proof.gz) strengthens three control
locations with oddness and an equality of two 62-bit words. All eight
entries in the original competition manifest report none or unknown.
The stored proof comes from c5ede1d. Generation and validation are
separate processes.

[check_guarded.py](../check_guarded.py) reads the single-output induction
obligation. It leaves the two current comparisons and one successor
comparison unconstrained in SAT. Any model of the original obligation
would still satisfy this relaxation. The checker recovers substitutions
only from bit equalities required by the top-level conjunction. It
applies them to a fresh copy of the successor logic, keeping references
to the original circuit on the right-hand side.

For each guard, the checker computes both sides of the word comparison
as a weighted difference modulo 2^64, with two zero low columns. Thus
a zero residue is equivalent to equality of the two 62-bit words. A
successor difference of zero proves the guarded comparison. A matching
or negated difference proves it under the additional premise that the
current comparison holds. The checker adds these implications until
Kissat proves UNSAT. This uses an independent Python polynomial
implementation and the transition checker in the trusted checking path.

```sh
nix develop --command cargo build --locked --release --example check_transition
export CERTIFAIGER_BIN="$checker/bin"
model="$data/bitlevel/safety/2025/sosylab/safety-func/nla-digbench/fermat1-ll.aig"
gzip -dc benchmarks/witnesses/fermat1-ll.proof.gz > "$tmp/fermat1-ll.proof"
CHECK_GUARDED=1 TRANSITION_CHECK="$PWD/target/release/examples/check_transition" \
    python3 -B benchmarks/check_split.py "$model" "$tmp/fermat1-ll.proof"
```

With ABC the 300-second limit for the complete check expired during
transition verification. The structural transition checker
above proved the transition miter identically zero. All nine obligations
were checked.

[guarded_variants.py](../guarded_variants.py) reproduces six diagnostic
circuits outside the timed suite. It swaps the two input words, exchanges
the first two 64-bit register banks, or rotates the ten control registers
by five places. In each case c5ede1d returned UNSAT and the proof passed
the nine checks above. Three other cases invert one next-state bit in
the residual, the second odd word or the 32-bit parameter. Each returned
SAT at depth two, and Certifaiger replayed all three counterexamples.
These transformations test sensitivity to layout and behavior within
one family. They supply no evidence about unrelated arithmetic problems.

```sh
"$CERTIFAIGER_BIN/aigtoaig" "$model" "$tmp/fermat.aag"
python3 -B benchmarks/guarded_variants.py "$tmp/fermat.aag" "$tmp/variants"
for aag in "$tmp"/variants/*.aag; do
    aig="${aag%.aag}.aig"
    "$CERTIFAIGER_BIN/aigtoaig" "$aag" "$aig"
    target/release/ric3 check "$aig" --ui false --cert "$aig.wit" ic3
    CHECK_GUARDED=1 TRANSITION_CHECK="$PWD/target/release/examples/check_transition" \
        python3 -B benchmarks/check_split.py "$aig" "$aig.wit"
done
```

## Two loops with distinct invariants

The PALS / Problem12 proof is about 38 MiB in ASCII. To regenerate
the proof and the three untimed [controls](../composed_variants.py),
set `solver` to the path of the `3b60a77` release binary. Keep the generator
from this directory when using a separate checkout for that binary.
The original has 432 latches, of which only two have a fixed reset.
Certifaiger checks the original and the strengthened invariant as
separate circuits. The induction query uses Kissat directly. The
transition check verifies the zero miter. Allow several minutes per proof.

```sh
export CERTIFAIGER_BIN="$checker/bin"
nix develop --command cargo build --release --locked --example check_transition
export TRANSITION_CHECK="$PWD/target/release/examples/check_transition"
model="$data/bitlevel/safety/2024/sosylab/combinations/pals_lcr.3.ufo.BOUNDED-6.pals+Problem12_label01.aig"
tmp=$(mktemp -d)
"$CERTIFAIGER_BIN/aigtoaig" "$model" "$tmp/program.aag"
python3 -B benchmarks/composed_variants.py "$tmp/program.aag" "$tmp/variants"
for file in "$tmp"/variants/*.aag; do
    "$CERTIFAIGER_BIN/aigtoaig" "$file" "${file%.aag}.aig"
done
for file in "$model" "$tmp"/variants/*.aig; do
    proof="$tmp/$(basename "$file").wit"
    "$solver" check "$file" --ui false --cert "$proof" ic3
    python3 -B benchmarks/check_split.py "$file" "$proof"
done
```

The renamed instance
exchanges the first two 32-bit data words, including their resets and
all fanouts. The solver used the composite invariant on this instance
and all nine obligations passed. The other two instances make a
transition to error location three legal from location one or two.
Both returned SAT at depth three. Certifaiger replayed both traces.
The edits to the validity logic changed the search path to ordinary IC3,
so these two runs check end-to-end behavior. Separate unit tests cover
rejection of incorrect invariant candidates and transitions leaving the
selected region.

## CV32E40X p567

The [p567 trace](cv32e40x-p567.cex.gz) reaches property 0 at depth 13.
IC3 found a path of depth 6 on the circuit with two clock phases per
step. It expanded the inputs, restored the clock values, and replayed
the path until the error in the second half of the last pair. Certifaiger
checked the resulting trace on the original circuit with 18 constraints.

```sh
model="$data/bitlevel/safety/2024/yosyshq/appnote_123/cv32e40x/yosyshq_appnote_123_cv32e40x-p567.aig"
gzip -dc benchmarks/witnesses/cv32e40x-p567.cex.gz > "$tmp/cv32e40x-p567.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/cv32e40x-p567.cex"
```

## cv32e40x-p524

This [state predicate](cv32e40x-p524.aag.gz) was derived in a separate
experiment with manually identified control signals. The solver never
reads it. The recorded 60 s runs retain the timeout. This is a two-step
induction argument for the original property. The 6,573 predicate inputs
are the original latches in file order. The predicate has 1,372 AND gates,
one output and no assumptions. It restricts the states in one clock phase.

The checker conjoins the predicate with safety. It searches for a first
violation at depth zero or one from the original initial states, then
for a violation after two safe steps starting from any state. Each
query uses only the original constraints up to its final step. All
three queries must be UNSAT. Use the AIGER utility `aigtoaig` and a
DIMACS solver such as Kissat.

```sh
model="$data/bitlevel/safety/2024/yosyshq/appnote_123/cv32e40x/yosyshq_appnote_123_cv32e40x-p524.aig"
tmp=$(mktemp -d)
aigtoaig "$model" "$tmp/model.aag"
gzip -dc benchmarks/witnesses/cv32e40x-p524.aag.gz > "$tmp/invariant.aag"
python3 -B benchmarks/check_induction.py "$tmp/model.aag" "$checker/bin/kissat" 2 \
    --predicate "$tmp/invariant.aag"
```

## Flute BGEU, BLT and SRAI

The default IC3 search found counterexamples at depth 529 for
[BGEU](ILA_Flute_BGEU_problem.cex.gz), [BLT](ILA_Flute_BLT_problem.cex.gz)
and [SRAI](ILA_Flute_SRAI_problem.cex.gz). Each witness contains the initial
register assignment and 530 input vectors. Certifaiger simulated all three
on the original AIGER circuits. The [replay records](../results/flute-retained.csv)
give SHA-256 digests for each model, solver binary and uncompressed trace.
They also cover a fresh XORI trace from the same binary.

```sh
tmp=$(mktemp -d)
for op in BGEU BLT SRAI; do
    stem="ILA_Flute_${op}_problem"
    model="$data/bitlevel/safety/2024/hkust/refinement_checking/bv/$stem.aig"
    gzip -dc "benchmarks/witnesses/$stem.cex.gz" > "$tmp/$stem.cex"
    "$checker/bin/check_sat" "$model" "$tmp/$stem.cex" || exit 1
done
```

## Flute XORI

[The counterexample](ILA_Flute_XORI_sanity.cex.gz) reaches property 0 at
depth 532. A diagnostic search simulated the first 513 steps and searched
the last 20 input frames symbolically. It allowed the SAT solver to choose
unspecified initial values for registers that hold their values until reset.
The witness includes the initial state and all 533 input vectors. Certifaiger
checked it on the original circuit.

This search used circuit-specific assumptions and ran outside the benchmark
harness. The timed e8327cc result remains a timeout. The solver does not load
the witness. To replay it independently, use the same data and checker
directories as above.

```sh
model="$data/bitlevel/safety/2024/hkust/refinement_checking/bv/ILA_Flute_XORI_sanity.aig"
tmp=$(mktemp -d)
gzip -dc benchmarks/witnesses/ILA_Flute_XORI_sanity.cex.gz > "$tmp/flute.cex"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/flute.cex"
```

The SHA-256 of the uncompressed witness is
`315366b8a4ad0e61cbdc3450ab0342af9e54f696b45b235aa5ba19978ad4e3fb`.

## xepic_a12

The default solver can now recover the slots and produce a standard
certificate directly. It reads only the circuit. To reproduce the run
and check the resulting proof, use the same data and checker as above.

```sh
model="$data/bitlevel/safety/2024/hkust/x-epic/xepic_a12.aig"
tmp=$(mktemp -d)
target/release/ric3 check "$model" --ui false --cert "$tmp/auto.proof" ic3
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/auto.proof"
```

To repeat the [variant checks](../results/slots-variants.csv), use the same
build on two randomly renumbered circuits and four circuits with errors.
The two renumberings should be safe. The remaining cases should give
counterexamples, including a failure at reset.

```sh
"$checker/bin/aigtoaig" "$model" "$tmp/model.aag"
python3 -B benchmarks/queue_variants.py "$tmp/model.aag" "$tmp/cases"
for source in "$tmp/cases/"*.aag; do
    variant="${source%.aag}"
    "$checker/bin/aigtoaig" "$source" "$variant.aig"
    target/release/ric3 check "$variant.aig" --ui false --cert "$variant.cert" ic3
    SEQUENTIAL=true "$checker/bin/check" "$variant.aig" "$variant.cert"
done
```

The following independent predicates record the earlier manual experiment.
The [compact predicate](xepic_a12.aag.gz) proves safety by three-step
induction. Its 1,137 inputs are the model latches in file order. It has
938 AND gates, one output and no constraints. The check conjoins it with
the original safety property. Kissat reported UNSAT for the first violation
at depths 0, 1 and 2 from reset and for the step at depth 3 from arbitrary
states. The original constraints apply at each frame of each query.

```sh
gzip -dc benchmarks/witnesses/xepic_a12.aag.gz > "$tmp/compact.aag"
python3 -B benchmarks/check_induction.py "$tmp/model.aag" "$checker/bin/kissat" 3 \
    --predicate "$tmp/compact.aag"
```

The [projection experiment](../../examples/project_invariant.rs) can derive
a second predicate from the [global relations](xepic_a12.seed.aag.gz) and
[slot layout](xepic_a12.groups.json). Both inputs were identified manually.
Each row contains a one-based occupancy latch index followed by the same
15 fields in the same order. The seed describes slot order, request and
response counts, and read position. It fails the induction step on its own.

```sh
gzip -dc benchmarks/witnesses/xepic_a12.seed.aag.gz > "$tmp/seed.aag"
cargo build --release --locked --example project_invariant
target/release/examples/project_invariant "$model" "$tmp/seed.aag" \
    benchmarks/witnesses/xepic_a12.groups.json "$tmp/derived.aag"
python3 -B benchmarks/check_induction.py "$tmp/model.aag" "$checker/bin/kissat" 3 \
    --predicate "$tmp/derived.aag"
```

The experiment enumerates distinct local states of occupied slots with
CaDiCaL. It starts at reset and repeatedly adds projected successors to one
shared table. At convergence it checks preservation of the seed, including
steps with no occupied successor. The table grows through 0, 32, 321, 891
and 953 entries. This yields a 1,951-gate predicate. The compact version
uses 21 shared clauses per occupied slot obtained in a separate reduction
experiment. Both versions passed all four independent checks. Neither
proof contributes to the timed results. The default solver reads none of
these files.

## Veer p7

The [two-step proof](veer-p7.cycle.gz) applies to the original bit-level
safety model with SHA-256
`7f2ba5d86418a24fdacb378731560939fa6bbe38ed23cf9c5310f4bb90cd3a00`.
Its uncompressed SHA-256 is
`ccb65780559f8f416a56d167b0b0ff788c3cc6d7777b585ecfc0547215bb2685`.
The [checker](../../examples/check_cycle.rs) reads only the original AIG
and the proposed clauses. It needs no knowledge of clock or reset signals.

```sh
model="$data/bitlevel/safety/2024/yosyshq/appnote_123/veer/yosyshq_appnote_123_veer-p7.aig"
tmp=$(mktemp -d)
export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_INCREMENTAL=false
cargo build --locked --release --example check_cycle --example derive_cycle
bin="${CARGO_TARGET_DIR:-target}/release"
gzip -dc benchmarks/witnesses/veer-p7.cycle.gz > "$tmp/veer-p7.cycle"
"$bin/examples/check_cycle" "$model" "$tmp/veer-p7.cycle"
"$bin/examples/check_cycle" "$model" "$tmp/veer-p7.cycle" --local
```

A line containing `stage` starts a nonempty CNF. Each subsequent row is
one clause of signed one-based latch positions in the original file.
Negative numbers denote negated latches. Empty lines and lines beginning
with `#` are ignored. The two stages here have 13,440 and 1,591 clauses.

Each window starts at reset, at the first stage, or at the second stage.
The checker excludes every bad property at both offsets and proves that
two transitions establish the next stage. The second stage repeats.
Only constraints up to the queried offset apply when checking a bad
property. The endpoint implications use both transitions' constraints.
This covers finite prefixes that have no legal continuation.

The default check uses CaDiCaL for every obligation. The `--local` option
uses the in-tree DAG solver to check final closure one clause at a time.
An inconclusive local check falls back to CaDiCaL. For the negative
control in the [paired checks](../results/veer-cycle-check.csv), append
`-5708` on a new line to force the slot to stay empty. Both modes reject it.

To search again, build the IC3 binary with the same
[static allocator settings](../README.md#reproduce) as the timing run.
Set `mi_lib` to the directory containing the static mimalloc archive.

```sh
cargo rustc --locked --release --bin ric3 -- -L "native=$mi_lib" -l static=mimalloc
timeout 60 taskset -c 4 "$bin/examples/derive_cycle" "$model" \
    "$bin/ric3" "$bin/examples/check_cycle" "$tmp/new.cycle"
```

The [search example](../../examples/derive_cycle.rs) infers the clock,
reset guards, fields and delayed event from the circuit. It runs IC3 on
a temporary auxiliary AIG. The child process's UNSAT verdict concerns
only that auxiliary property. The example writes the requested output
after the original-model check succeeds. It accepts no hint or proof file.
This experimental format is separate from the ordinary rIC3 certificate
path. The default solver has no dependency on the examples or witness.

### Standard AIGER witness

Use the same `checker` directory as above. The checker can export the
archived clauses, or the search can export a fresh witness by appending
`--export "$tmp/veer-p7.aag"` to the `derive_cycle` command.

```sh
"$bin/examples/check_cycle" "$model" "$tmp/veer-p7.cycle" --local \
    --export "$tmp/veer-p7.aag"
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/veer-p7.aag"
```

The witness adds a phase bit and one cycle of input and latch history.
On even steps it requires reset or one of the two predicates. On odd
steps it requires the saved state to meet the same condition and the
saved transition to justify the current state. Both phases retain the
original bad property. The generated file is 16,606,218 bytes with SHA-256
`22c1730d57e7dadfb9d98d01ba32388ac69efb4e06d4a70784d125bbd292fd52`.
Certifaiger 10.4.1 reported `valid witness` after
[all nine checks](../results/veer-cycle-certifaiger.csv).
The 132.995 s external check is separate from the
[57.279 s search and export](../results/veer-cycle-search.csv).

### Default IC3 command

The adaptive AIGER path now shares the [projection](../../src/ic3/delayed/project.rs)
and [original-model checks](../../src/ic3/delayed/check.rs) with the examples.
It runs the auxiliary IC3 search in memory and exports the usual two-step
induction witness. The solver reads only the original circuit.

```sh
taskset -c 4 "$bin/ric3" check "$model" --ui false --cert "$tmp/default.aag" ic3
SEQUENTIAL=true "$checker/bin/check" "$model" "$tmp/default.aag"
```

The integrated build produced a 16,957,786-byte AIGER file with SHA-256
`0827a5d8a823fee3c43a57b6e6ea4cee67a3b7861b87c14f857f0fa33856979f`.
Certifaiger reported `valid witness` after [all nine checks](../results/delayed-write-certifaiger.csv).
The independent check took 105.603 s following the 56.230 s run with export.
The example above adds its own phase latch. The integrated witness uses
the existing toggling latch to identify the phase.
