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
from contextlib import contextmanager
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
                seconds = float(row["time_real"])
                if suite == "60-120":
                    if result in {"SAT", "UNSAT"} and 60 < seconds <= 120:
                        selected.append(model)
                elif suite == "all" or (seconds <= 1) == (suite == "sample"):
                    selected.append(model)
    count = {"sample": 126, "remaining": 204, "all": 330, "60-120": 12}[suite]
    if len(selected) != count or len(set(selected)) != count:
        raise ValueError("unexpected competition CSV")
    return [(name, expected.get(name)) for name in selected]


def measure(binary, model, timeout, options=()):
    start = time.monotonic()
    try:
        proc = subprocess.run(
            [binary, "check", model, "--ui", "false", "ic3", *options],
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


def difficulty_report(data, models):
    """Use published times so neither local binary defines which cases are hard."""
    expected = dict(cases(data, "all"))
    if models.keys() != expected.keys() or any(len(rows) != 1 for rows in models.values()):
        raise ValueError("difficulty breakdown requires one trial on all 330 models")
    groups = {"<=1s": [], "1-60s": [], ">60s": [], "unsolved": []}
    with (data / "hwmcc25-bitlevel-safety.csv").open() as file:
        for row in csv.DictReader(file):
            if row["config"] != "ric3":
                continue
            model = row["benchmark"]
            result = models[model][0]
            answers = {result["base"], result["new"], expected[model]} - {"TIMEOUT", None}
            if len(answers) > 1 or not answers <= {"SAT", "UNSAT"}:
                raise ValueError(f"inconsistent verdicts for {model}")
            seconds = float(row["time_real"])
            if row["result"].upper() not in {"SAT", "UNSAT"}:
                group = "unsolved"
            elif seconds <= 1:
                group = "<=1s"
            elif seconds <= 60:
                group = "1-60s"
            else:
                group = ">60s"
            groups[group].append(result)
    groups["all"] = [row for group in groups.values() for row in group]
    print("Official ric3   count  both  new_only  base_only  neither  slower_both  speedup")
    for name, rows in groups.items():
        both = [r for r in rows if r["base"] != "TIMEOUT" and r["new"] != "TIMEOUT"]
        gained = sum(r["new"] != "TIMEOUT" for r in rows) - len(both)
        lost = sum(r["base"] != "TIMEOUT" for r in rows) - len(both)
        neither = len(rows) - len(both) - gained - lost
        slower = sum(float(r["new_s"]) > float(r["base_s"]) for r in both)
        speedup = sum(float(r["base_s"]) for r in rows) / sum(float(r["new_s"]) for r in rows)
        print(f"{name:14} {len(rows):6} {len(both):5} {gained:9} {lost:10} "
              f"{neither:8} {slower:12} {speedup:7.2f}x")


@contextmanager
def full_run_lock(data, enabled):
    """Serialize full measurements using the same local results index."""
    if not enabled:
        yield
        return
    import fcntl
    with (data / "hwmcc25-bitlevel-safety.csv").open() as index:
        fcntl.flock(index, fcntl.LOCK_EX)
        yield


def candidate_changes(models, previous):
    """Track regressions even when both paired binaries timed out."""
    with previous.open(newline="") as file:
        rows = list(csv.DictReader(file))
    old = {row["model"]: row["new"] for row in rows}
    if (len(old) != len(rows) or old.keys() != models.keys()
            or any(len(current) != 1 for current in models.values())):
        raise ValueError("candidate comparison requires one trial on identical model sets")
    changes = {"lost": [], "gained": []}
    for name, before in old.items():
        after = models[name][0]["new"]
        if not {before, after} <= {"SAT", "UNSAT", "TIMEOUT"}:
            raise ValueError(f"unexpected verdict for {name}")
        if before == after:
            continue
        if "TIMEOUT" not in (before, after):
            raise ValueError(f"candidate verdicts disagree for {name}")
        changes["lost" if after == "TIMEOUT" else "gained"].append(name)
    return changes


def report(path, data=None, previous=None):
    models = defaultdict(list)
    with path.open(newline="") as file:
        for row in csv.DictReader(file):
            models[row["model"]].append(row)
    if not models:
        raise ValueError("no results")
    flags = {row.get("base_flags", "") for rows in models.values() for row in rows}
    if len(flags) != 1:
        raise ValueError("mixed baseline configurations")
    if flags != {""}:
        print(f"Diagnostic comparison within one binary, baseline options {flags.pop()}")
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
    if data:
        difficulty_report(data, models)
    if previous:
        for kind, names in candidate_changes(models, previous).items():
            print(f"Models {kind} since {previous.name}  {len(names)}")
            for name in sorted(names):
                print(f"  {name}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    summary = commands.add_parser("report", help="summarize saved measurements")
    summary.add_argument("results", type=Path)
    summary.add_argument("--data", type=Path, help="group a single full run by official ric3 time")
    summary.add_argument("--previous", type=Path, help="list candidate changes from another single run")
    parser = commands.add_parser("run", help="compare two binaries")
    parser.add_argument("data", type=Path)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--compare-adaptive", action="store_true",
                        help="use the same binary twice, disabling adaptive search on the baseline side")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--suite", choices=["sample", "remaining", "all", "60-120"], default="sample")
    scope.add_argument("--lost-from", type=Path, help="retry baseline-only solves from a saved comparison")
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--output", type=Path, default=Path("times.csv"))
    args = cli.parse_args()
    if args.command == "report":
        return report(args.results, args.data, args.previous)
    if not math.isfinite(args.timeout) or args.timeout <= 0 or args.jobs < 1 or args.repeat < 1:
        parser.error("timeout, jobs and repeat must be positive")
    if args.lost_from:
        with args.lost_from.open() as file:
            lost = {r["model"] for r in csv.DictReader(file)
                    if r["base"] in {"SAT", "UNSAT"} and r["new"] == "TIMEOUT"}
        selected = [(m, result) for m, result in cases(args.data, "all") if m in lost]
        if not lost or len(selected) != len(lost):
            parser.error("expected at least one baseline-only solve on known models")
    else:
        selected = cases(args.data, args.suite)
    binaries = [args.baseline.resolve(), args.candidate.resolve()]
    if args.compare_adaptive and binaries[0] != binaries[1]:
        parser.error("--compare-adaptive requires two paths to the same binary")
    options = [("--adaptive", "false") if args.compare_adaptive else (), ()]

    def compare(item):
        index, (name, expected) = item
        model = args.data / "bitlevel/safety" / name
        rows = []
        verdict = expected
        for trial in range(args.repeat):
            samples = [None, None]
            first = (trial + index) % 2
            for i in (first, 1 - first):
                samples[i] = measure(binaries[i], model, args.timeout, options[i])
                result, _ = samples[i]
                if result != "TIMEOUT":
                    if verdict and verdict != result:
                        raise RuntimeError(f"{binaries[i]} {name}: expected {verdict}, got {result}")
                    verdict = result
            rows.append([name, expected, trial, *samples[0], *samples[1]])
            if args.compare_adaptive:
                rows[-1].append(" ".join(options[0]))
        return rows

    with (
        full_run_lock(args.data, args.suite == "all"),
        args.output.open("w", newline="") as file,
        ThreadPoolExecutor(args.jobs) as pool,
    ):
        writer = csv.writer(file, lineterminator="\n")
        fields = ["model", "expected", "trial", "base", "base_s", "new", "new_s"]
        if args.compare_adaptive:
            fields.append("base_flags")
        writer.writerow(fields)
        for rows in pool.map(compare, enumerate(selected)):
            writer.writerows(rows)
            file.flush()
        report(args.output)


if __name__ == "__main__":
    main()
