"""Compare audited 330-model runs without cherry-picking a binary for each model."""

import argparse
import csv
from dataclasses import dataclass, field
from pathlib import Path

from full_audit import audit, totals
from recheck import flagged

RESULTS = Path(__file__).parent / "results"


def load(revision):
    rows = audit(RESULTS / f"all-{revision}-60.csv", RESULTS / f"certificates-{revision}.csv")
    return {row["model"]: row for row in rows}


def sources(names):
    groups = {}
    for name in names:
        _, source, _ = name.split("/", 2)
        groups.setdefault(source, set()).add(name)
    yield from sorted(groups.items())


def subsets(names, data, by_source=False):
    with (RESULTS / "sample.csv").open() as file:
        sample = {r["model"] for r in csv.DictReader(file)}
    if len(sample) != 126 or not sample <= names:
        raise ValueError("sample does not match full suite")
    yield "all", names
    yield "sample", sample
    yield "outside sample", names - sample
    hard = (RESULTS / "hard-models.txt").read_text().splitlines()
    if len(hard) != 106 or len(set(hard)) != 106 or not set(hard) <= names:
        raise ValueError("hard group does not match full suite")
    if data:
        with (data / "hwmcc25-bitlevel-safety.csv").open() as file:
            rows = [r for r in csv.DictReader(file) if r["config"] == "ric3"]
        if len(rows) != len(names) or {r["benchmark"] for r in rows} != names:
            raise ValueError("competition index does not match full suite")
        official = {
            r["benchmark"] for r in rows
            if r["result"].upper() not in {"SAT", "UNSAT"} or float(r["time_real"]) > 60
        }
        if set(hard) != official:
            raise ValueError("hard group disagrees with competition index")
    yield "over 60s or unsolved", set(hard)
    if by_source:
        yield from sources(names)


@dataclass
class History:
    always: int = 0
    never: int = 0
    changes: list = field(default_factory=list)
    losses: list = field(default_factory=list)
    slower: list = field(default_factory=list)
    persistent: list = field(default_factory=list)


def summary(models, runs):
    result = History()
    for name in sorted(models):
        rows = [run[name] for run in runs]
        answers = {r[k] for r in rows for k in ("base", "new")} - {"TIMEOUT"}
        if len(answers) > 1:
            raise ValueError(f"verdict changed across runs for {name}")
        solved = [r["new"] != "TIMEOUT" for r in rows]
        if all(solved):
            result.always += 1
        elif any(solved):
            result.changes.append(name)
        else:
            result.never += 1
        if any(r["base"] != "TIMEOUT" and not ok for r, ok in zip(rows, solved)):
            result.losses.append(name)
        if all(float(r["base_s"]) < float(r["new_s"]) for r in rows):
            result.slower.append(name)
        if all(flagged(r) for r in rows):
            result.persistent.append(name)
    return result


def report(revisions, data=None, by_source=False):
    if len(set(revisions)) != len(revisions) or len(revisions) < 2:
        raise ValueError("provide at least two distinct revisions")
    runs = [load(rev) for rev in revisions]
    print("Candidate solves across revisions. Ratios use each run's own baseline.")
    print("group                  all  some  none  any loss  always slower  always flagged  speedups")
    details = set()
    for label, models in subsets(set(runs[0]), data, by_source):
        stat = summary(models, runs)
        ratios = []
        for run in runs:
            base, new = totals([run[m] for m in models])
            ratios.append(f"{base / new:.2f}x")
        print(f"{label:21} {stat.always:4} {len(stat.changes):5} {stat.never:5} "
              f"{len(stat.losses):9} {len(stat.slower):14} {len(stat.persistent):15}  "
              f"{' '.join(ratios)}")
        if label == "all":
            details.update(stat.changes + stat.losses + stat.slower + stat.persistent)
    print("Intermittent solves, paired losses or persistent slowdowns. Baseline/candidate seconds")
    print(" ".join(revisions))
    for name in sorted(details):
        pairs = []
        for run in runs:
            row = run[name]
            pairs.append("/".join("TO" if row[k] == "TIMEOUT" else f"{float(row[k+'_s']):.3f}"
                                  for k in ("base", "new")))
        print(name, *pairs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revisions", nargs="+")
    parser.add_argument("--data", type=Path, help="verify hard group against official ric3 times")
    parser.add_argument("--by-source", action="store_true",
                        help="group all years by the source directory in the HWMCC manifest")
    args = parser.parse_args()
    report(args.revisions, args.data, args.by_source)
