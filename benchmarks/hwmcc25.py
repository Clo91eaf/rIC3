"""Compare single-thread IC3 on HWMCC'25 bit-level safety (see README.md)."""

import argparse
import csv
import math
import os
import re
import statistics
import subprocess
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def cases(data, suite):
    expected = {}
    selected = []
    with (data / "hwmcc25-bitlevel-safety.csv").open() as file:
        for row in csv.DictReader(file):
            model = row["benchmark"]
            result = row["result"].upper()
            if result in {"SAT", "UNSAT"}:
                if expected.setdefault(model, result) != result:
                    raise ValueError(f"conflicting competition results for {model}")
            if row["config"] == "ric3":
                small = float(row["time_real"]) <= 1
                if suite == "all" or small == (suite == "sample"):
                    selected.append(model)
    count = {"sample": 126, "remaining": 204, "all": 330}[suite]
    if len(selected) != count or len(set(selected)) != count:
        raise ValueError("unexpected competition CSV")
    return [(name, expected.get(name)) for name in selected]


def measure(binary, model, timeout):
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [binary, "check", model, "--ui", "false", "ic3"],
            env=dict(os.environ, RUST_LOG="error"),
            capture_output=True, text=True, timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT", timeout
    elapsed = time.monotonic() - start
    results = re.findall(r"^(SAT|UNSAT|UNKNOWN)\(p0\)$", proc.stdout, re.M)
    if proc.returncode or len(results) != 1 or results[0] == "UNKNOWN":
        raise RuntimeError(f"{binary} {model}: {proc.stdout} {proc.stderr}")
    return results[0], elapsed


def report(path):
    models = defaultdict(list)
    with path.open(newline="") as file:
        for row in csv.DictReader(file):
            models[row["model"]].append(row)
    if not models:
        raise ValueError("no results")
    totals = []
    solved = [0, 0]
    common = []
    repeats = len(next(iter(models.values())))
    for name, rows in models.items():
        if sorted(int(r["trial"]) for r in rows) != list(range(repeats)):
            raise ValueError(f"inconsistent trial numbers for {name}")
        times = [statistics.median(float(r[key]) for r in rows) for key in ("base_s", "new_s")]
        totals.append(times)
        success = [all(r[key] != "TIMEOUT" for r in rows) for key in ("base", "new")]
        for i, ok in enumerate(success):
            solved[i] += ok
        if all(success):
            common.append(times)
    base, new = map(sum, zip(*totals))
    print(f"Solved in every repetition: baseline {solved[0]}, candidate {solved[1]} of {len(totals)}")
    print(f"Total of per-model medians (timeouts capped): {base:.3f}s / {new:.3f}s = {base/new:.2f}x")
    print(f"Median per-model speedup: {statistics.median(b/n for b, n in totals):.2f}x")
    print(f"Faster on {sum(b > n for b, n in totals)}, slower on {sum(b < n for b, n in totals)}")
    if common:
        base, new = map(sum, zip(*common))
        print(f"Speedup on {len(common)} consistently solved by both: {base/new:.2f}x")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    summary = commands.add_parser("report", help="summarize saved measurements")
    summary.add_argument("results", type=Path)
    parser = commands.add_parser("run", help="compare two binaries")
    parser.add_argument("data", type=Path)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--suite", choices=["sample", "remaining", "all"], default="sample")
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--output", type=Path, default=Path("times.csv"))
    args = cli.parse_args()
    if args.command == "report":
        return report(args.results)
    if not math.isfinite(args.timeout) or args.timeout <= 0 or args.jobs < 1 or args.repeat < 1:
        parser.error("timeout, jobs and repeat must be positive")
    selected = cases(args.data, args.suite)
    binaries = [args.baseline.resolve(), args.candidate.resolve()]

    def compare(item):
        index, (name, expected) = item
        model = args.data / "bitlevel/safety" / name
        rows = []
        verdict = expected
        for trial in range(args.repeat):
            samples = [None, None]
            first = (trial + index) % 2
            for i in (first, 1 - first):
                samples[i] = measure(binaries[i], model, args.timeout)
                result, _ = samples[i]
                if result != "TIMEOUT":
                    if verdict and verdict != result:
                        raise RuntimeError(f"{binaries[i]} {name}: expected {verdict}, got {result}")
                    verdict = result
            rows.append([name, expected, trial, *samples[0], *samples[1]])
        return rows

    with args.output.open("w", newline="") as file, ThreadPoolExecutor(args.jobs) as pool:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(["model", "expected", "trial", "base", "base_s", "new", "new_s"])
        for rows in pool.map(compare, enumerate(selected)):
            writer.writerows(rows)
            file.flush()
    report(args.output)


if __name__ == "__main__":
    main()
