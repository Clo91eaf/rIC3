"""Run one-step prefix implications on the Newton circuit. Writes CSV to stdout."""

import argparse
import csv
import hashlib
import io
import struct
import subprocess
import sys
import time
from pathlib import Path


MODEL = "93c9aeeacd04d19642eb0127bea6e8a45c1a90c582b422dbb00a5e4e656fdd15"


def bits(value):
    return int.from_bytes(struct.pack(">d", value), "big")


def prefix(word, data, count):
    return [
        edge ^ (1 - (data >> (len(word) - 1 - i) & 1))
        for i, edge in enumerate(word[:count])
    ]


def queries(model):
    # Only this generator knows the state layout. Guard the mapping against
    # changes in SSA numbering, bit order or the valid-transition relation.
    raw = model.read_bytes()
    if hashlib.sha256(raw).hexdigest() != MODEL:
        raise ValueError("expected the HWMCC25 sqrt_Newton_pseudoconstant.aig")
    stream = io.BytesIO(raw)
    _, _, inputs, latches, *_ = stream.readline().split()
    state = [2 * (int(inputs) + 1 + i) for i in range(int(latches))]
    nxt = [int(stream.readline().split()[0]) for _ in state]
    for d in (2, 3, 7, 13, 19, 20):
        x = 1 / d
        for step in range(8):
            # Floating-point calculations only propose the box and the
            # conclusion. The AIG defines the actual transition semantics.
            candidate = x * (1.5 - 0.5 * d * x * x)
            assume = [nxt[0], state[0], state[1]]
            for start, data, width, free in (
                (2, 2, 3, 0),
                (5, bits(1e-6), 64, 0),
                (69, bits(1e-8), 64, 0),
                (133, bits(d), 64, 0),
                (197, bits(x), 64, 25),
                (261, bits(x), 64, 25),
                (325, step, 32, 0),
                (357, 1, 32, 0),
                (389, bits(d), 64, 21),
            ):
                assume.extend(prefix(state[start : start + width], data, width - free))
            goal = prefix(nxt[197:261], bits(candidate), 20)
            yield d, step, assume, goal
            x = candidate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--runs", type=int, default=2)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("at least one run is required")
    cases = list(queries(args.model))
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["run", "mode", "d", "step", "result", "query_ms", "batch_ms"])

    def run(mode, ids, trial, limit):
        lines = []
        for i in ids:
            _, _, assume, goal = cases[i]
            if mode == "feasible":
                goal = [0]  # A counterexample to A => false witnesses A.
            lines.append(" ".join(map(str, [*assume, "=>", *goal])))
        engine = "exact" if mode in ("feasible", "recheck", "remaining") else mode
        start = time.monotonic()
        proc = subprocess.run(
            [args.binary, args.model, engine, str(limit)],
            text=True, input="\n".join(lines) + "\n", stdout=subprocess.PIPE, check=True,
        )
        total = (time.monotonic() - start) * 1000
        rows = list(csv.DictReader(io.StringIO(proc.stdout)))
        results = {}
        for j, (i, row) in enumerate(zip(ids, rows, strict=True)):
            if int(row["query"]) != j:
                raise ValueError("out-of-order result")
            result = row["result"]
            if mode == "feasible" and result == "counterexample":
                result = "feasible"
            writer.writerow([trial, mode, *cases[i][:2], result, row["ms"], f"{total:.3f}"])
            results[i] = result
        sys.stdout.flush()
        return results

    all_ids = range(len(cases))
    claims = set()
    for trial in range(args.runs):
        modes = ["exact", "interval", "split", "bounds", "hybrid"]
        if trial % 2:
            modes.reverse()
        for mode in modes:
            results = run(mode, all_ids, trial, 1500)
            claims.update(i for i, r in results.items() if r == "proved")
    if set(run("feasible", all_ids, 0, 10000).values()) != {"feasible"}:
        raise RuntimeError("unconfirmed or infeasible hypotheses")
    if claims and set(run("recheck", sorted(claims), 0, 20000).values()) != {"proved"}:
        raise RuntimeError("unconfirmed implication")
    remaining = sorted(set(all_ids) - claims)
    if remaining:
        run("remaining", remaining, 0, 25000)


if __name__ == "__main__":
    main()
