"""Audit committed 330-model, 60-second results and show sensitivity to each source."""

import argparse
import csv
import math
import re
from collections import defaultdict
from pathlib import Path

from recheck import flagged


def read_rows(path):
    rows = {}
    with path.open(newline="") as file:
        for row in csv.DictReader(file):
            key = row["model"]
            if key in rows:
                raise ValueError(f"duplicate {key} in {path}")
            rows[key] = row
    return rows


def audit(results, certificates):
    # The initial 60 s run supplies the fixed competition manifest.
    manifest = read_rows(Path(__file__).parent / "results" / "all-60.csv")
    rows = read_rows(results)
    proofs = read_rows(certificates)
    if len(rows) != 330 or rows.keys() != manifest.keys():
        raise ValueError("expected exactly the 330 bit-level safety models")
    solved = set()
    for name, row in rows.items():
        if row.get("base_flags"):
            raise ValueError("diagnostic comparisons cannot be used as baseline runs")
        expected = manifest[name]["expected"]
        if row["trial"] != "0" or row["expected"] != expected:
            raise ValueError(f"unexpected trial or competition result for {name}")
        answers = {row["base"], row["new"], expected} - {"TIMEOUT", ""}
        if len(answers) > 1 or not answers <= {"SAT", "UNSAT"}:
            raise ValueError(f"inconsistent verdicts for {name}")
        for key in ("base", "new"):
            seconds = float(row[key + "_s"])
            if row[key] not in {"SAT", "UNSAT", "TIMEOUT"} or not 0 < seconds <= 60:
                raise ValueError(f"invalid result or timing for {name}")
            if row[key] == "TIMEOUT" and seconds != 60:
                raise ValueError(f"timeout cost is not 60 s for {name}")
        if row["new"] == "TIMEOUT":
            continue
        proof = proofs.get(name, {})
        if (proof.get("result") != row["new"]
                or proof.get("certificate") not in {"valid", "valid_abc_9", "valid_split_9"}
                or not re.fullmatch("[0-9a-f]{64}", proof.get("sha256", ""))):
            raise ValueError(f"missing or inconsistent certificate record for {name}")
        solved.add(name)
    if proofs.keys() != solved:
        raise ValueError("certificate records do not match the candidate solves")
    return list(rows.values())


def totals(rows):
    return tuple(math.fsum(float(r[k]) for r in rows) for k in ("base_s", "new_s"))


def paired_costs(rows):
    groups = defaultdict(list)
    for row in rows:
        groups[row["base"] != "TIMEOUT", row["new"] != "TIMEOUT"].append(row)
    for key, label in [((True, True), "both solved"), ((False, True), "candidate only"),
                       ((True, False), "baseline only"), ((False, False), "both timeout")]:
        subset = groups[key]
        yield label, len(subset), *totals(subset)


def timeout_budget(rows):
    """Maximum mean time for newly solved models if existing solves stay fixed."""
    base, _ = totals(rows)
    solved = [float(r["new_s"]) for r in rows if r["new"] != "TIMEOUT"]
    count = len(rows) - len(solved)
    available = base / 10 - math.fsum(solved)
    for rescued in range(1, count + 1):
        remaining = available - 60 * (count - rescued)
        if remaining > 0:
            yield rescued, min(60.0, remaining / rescued)


def summarize(rows):
    groups = defaultdict(list)
    for row in rows:
        groups[row["model"].split("/")[1]].append(row)
    base, new = totals(rows)
    budget = base / 10
    timeouts = sum(r["new"] == "TIMEOUT" for r in rows)
    print(f"{base:.3f} / {new:.3f} s = {base/new:.4f}x")
    print(f"10x budget {budget:.3f} s, candidate timeouts {timeouts} x 60 = {timeouts*60} s")
    print(f"At most {math.ceil(budget/60)-1} timeouts even with negligible solve times")
    if new > budget:
        print(f"Gap to 10x {new-budget:.3f} s")
        options = list(timeout_budget(rows))
        if options:
            print("With existing solves unchanged, newly solved count and maximum mean time")
            # Limit output for older runs with many timeouts.
            if len(options) > 6:
                options = [options[0], options[-1]]
            for count, mean in options:
                print(f"{count:5} {mean:8.3f} s")
        else:
            print("Existing solves alone exhaust the 10x budget")
    print("paired outcome  count    base(s)     new(s)   saved(s)")
    for label, count, b, n in paired_costs(rows):
        print(f"{label:15} {count:5} {b:10.2f} {n:10.2f} {b-n:10.2f}")
    print("source      count  base   new  gain  loss  slower  flagged  ratio  excluding")
    for source, subset in sorted(groups.items()):
        b, n = totals(subset)
        before = sum(r["base"] != "TIMEOUT" for r in subset)
        after = sum(r["new"] != "TIMEOUT" for r in subset)
        common = [r for r in subset if "TIMEOUT" not in (r["base"], r["new"])]
        slower = sum(float(r["new_s"]) > float(r["base_s"]) for r in common)
        flags = sum(flagged(r) for r in subset)
        print(f"{source:11} {len(subset):5} {before:5} {after:5} {after-len(common):5} "
              f"{before-len(common):5} {slower:7} {flags:8} {b/n:5.2f}x {(base-b)/(new-n):8.2f}x")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    summarize(audit(args.results, args.certificates))
