"""Recheck slowdowns in a single-trial HWMCC comparison, alternating configurations."""

import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from hwmcc25 import measure


def flagged(row):
    """Include all lost solves and slowdowns of at least 20% and half a second."""
    base, new = float(row["base_s"]), float(row["new_s"])
    return row["base"] != "TIMEOUT" and (
        row["new"] == "TIMEOUT" or (new >= 1.2 * base and new - base >= 0.5)
    )


def variants(profile):
    # Diagnostic configurations for the two policies observed in the 15 s run.
    # Every explicit variant starts with adaptive selection disabled.
    result = {"base": [], "new": [], "off": ["--adaptive", "false"]}
    off = result["off"]
    reduced = ["--scorr", "false", "--frts", "false"]
    if profile == "inn":
        result.update({
            "without_inn": off + ["--ctg", "false"] + reduced,
            "restore_ctg": off + ["--inn"] + reduced,
            "restore_preproc": off + ["--inn", "--ctg", "false"],
        })
    if profile == "abstraction":
        abstract = ["--abs-cst", "--abs-trans", "--dynamic", "--drop-po", "false"]
        result.update({
            "without_abstraction": off + ["--dynamic", "--drop-po", "false"] + reduced,
            "without_dynamic": off + ["--abs-cst", "--abs-trans", "--drop-po", "false"] + reduced,
            "restore_preproc": off + abstract,
        })
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("--exclude", type=Path, help="skip models flagged in an earlier comparison")
    parser.add_argument("--profiles", type=Path, help="CSV with model,profile for extra variants")
    parser.add_argument("--all-slower", action="store_true",
                        help="also repeat slowdowns below 20 percent or half a second")
    parser.add_argument("--concurrent", action="store_true", help="run variants in parallel")
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--output", type=Path, default=Path("recheck.csv"))
    args = parser.parse_args()
    if args.timeout <= 0 or args.jobs <= 0:
        parser.error("timeout and jobs must be positive")
    profiles = {}
    if args.profiles:
        with args.profiles.open() as file:
            for row in csv.DictReader(file):
                if row["profile"] not in {"inn", "abstraction"}:
                    parser.error("unknown profile")
                profiles[row["model"]] = row["profile"]
    def include(row):
        return flagged(row) or (args.all_slower and row["base"] != "TIMEOUT"
                                and float(row["new_s"]) > float(row["base_s"]))

    exclude = set()
    if args.exclude:
        with args.exclude.open() as file:
            exclude = {row["model"] for row in csv.DictReader(file) if include(row)}
    with args.results.open() as file:
        selected = [row for row in csv.DictReader(file)
                    if row["model"] not in exclude and include(row)]
    if len({row["model"] for row in selected}) != len(selected):
        parser.error("use single-trial input")

    def tasks():
        for index, row in enumerate(selected):
            configs = list(variants(profiles.get(row["model"])).items())
            requests = []
            for trial in range(3):
                first = (index + trial * (len(configs) // 3)) % len(configs)
                for label, flags in configs[first:] + configs[:first]:
                    request = (row, trial, label, flags)
                    if args.concurrent:
                        yield [request]
                    else:
                        requests.append(request)
            if requests:
                yield requests

    def compare(requests):
        results = []
        for row, trial, label, flags in requests:
            name = row["model"]
            model = args.data / "bitlevel/safety" / name
            binary = args.baseline if label == "base" else args.candidate
            verdict, elapsed = measure(binary.resolve(), model, args.timeout, flags)
            if verdict != "TIMEOUT" and verdict != row["base"]:
                raise RuntimeError(f"{label} {name}: inconsistent result {verdict}")
            results.append([name, trial, label, " ".join(flags), verdict, elapsed])
        return results

    with args.output.open("w", newline="") as file, ThreadPoolExecutor(args.jobs) as pool:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(["model", "trial", "variant", "flags", "result", "seconds"])
        for results in pool.map(compare, tasks()):
            writer.writerows(results)
            file.flush()


if __name__ == "__main__":
    main()
