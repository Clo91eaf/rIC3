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
