"""Group paired wall times by the diagnostics of separate certificate replays."""

import argparse
import csv
import hashlib
import re
from collections import defaultdict
from pathlib import Path

from full_audit import audit, read_rows, totals


# Only match completion messages. Several search paths share a message.
# In particular finding register correspondences is a preprocessing step.
MARKERS = (
    # These completion messages are emitted by the certificate producer.
    # A nested search without a certificate tracer cannot claim its result.
    ("frame propagation", r"closed frames by propagation at level \d+"),
    ("frame blocking", r"closed frames during blocking at level \d+"),
    ("obligation trace", r"reached the initial frame through obligations at depth \d+"),
    ("reset projection", r"proved reset projection with \d+ exceptions"),
    ("reset closure", r"proved reset closure with \d+ exceptions"),
    ("paired proof", r"verified \d+ clauses across a two-step clock cycle"),
    ("paired path", r"replayed (paired IC3 obligations|a paired clock path)"),
    ("clock constants", r"proved safety using constants preserved"),
    ("slot invariant", r"proved an ordered pool of \d+ transaction slots by \d+-step induction"),
    ("queue invariant", r"verified a two-step queue invariant"),
    ("pipeline trace", r"replayed a pipeline trace"),
    ("lookahead", r"lookahead (found|replayed)|replayed a counterexample before restart"),
    ("segmented trace", r"verified a counterexample with affine segments"),
    ("symbolic suffix", r"replayed a symbolic suffix after \d+ initialization steps"),
    ("guided trace", r"replayed a (branch exit|concrete branch|concrete trace)"),
    ("trace search", r"search found a concrete trace"),
    ("program locations", r"proved a composite invariant over program locations"),
    ("backward closure", r"proved a backward closure over word predicates"),
    ("case split", r"ruled out all two-step predecessors"),
    ("word bounds", r"proved a bounded difference invariant"),
    ("product", r"proved a modular product invariant"),
    ("stage history", r"proved a pipeline comparison with stage history"),
    ("guarded comparison", r"proved a guarded comparison"),
    ("induction", r"excluded all \d+-step paths"),
    ("sampling", r"excluded errors with \d+ sampled transitions"),
    ("explicit states", r"found a closed set|closed \d+ live states"),
    ("control states", r"closed \d+ control states"),
    ("ternary cover", r"proved a ternary cover of \d+ cubes"),
    ("strengthening", r"proved a strengthened invariant"),
)


def classify(log):
    messages = re.findall(r"^\[[^\n]*? INFO\] IC3 (.+)$", log, re.M)
    for group, pattern in MARKERS:
        for line in messages:
            if re.match(pattern, line):
                return group, line
    # A frame count alone does not tell us how the search ended.
    return "unclassified", ""


def collect(rows, certificates, logs):
    for row in rows:
        name, verdict = row["model"], row["new"]
        if verdict == "TIMEOUT":
            continue
        path = logs / name
        log = path.with_suffix(".log").read_text()
        proof = path.with_suffix(".cex" if verdict == "SAT" else ".proof")
        digest = hashlib.sha256(proof.read_bytes()).hexdigest()
        if digest != certificates[name]["sha256"]:
            raise ValueError(f"replay certificate differs for {name}")
        if re.findall(r"^(SAT|UNSAT|UNKNOWN)\(p0\)$", log, re.M) != [verdict]:
            raise ValueError(f"inconsistent replay for {name}")
        yield name, digest, *classify(log)


def report(rows, certificates, evidence):
    if evidence.keys() != certificates.keys():
        raise ValueError("expected exactly the certified solves")
    groups = defaultdict(list)
    for row in rows:
        name = row["model"]
        group = "timeout"
        if row["new"] != "TIMEOUT":
            entry = evidence[name]
            group = entry["route"]
            line = entry["message"]
            if (entry["sha256"] != certificates[name]["sha256"]
                    or classify(f"[replay INFO] IC3 {line}") != (group, line)):
                raise ValueError(f"inconsistent route for {name}")
        groups[group].append(row)
    print("Replay diagnostic       count  new solves   base(s)    new(s)  saved(s)")
    for group, subset in sorted(groups.items(), key=lambda item: -totals(item[1])[1]):
        a, b = totals(subset)
        gained = sum(r["base"] == "TIMEOUT" and r["new"] != "TIMEOUT" for r in subset)
        print(f"{group:22} {len(subset):5} {gained:11} {a:9.2f} {b:9.2f} {a-b:9.2f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("routes", type=Path)
    parser.add_argument("--logs", type=Path, help="extract a fresh routes CSV from certificate replays")
    args = parser.parse_args()
    rows = audit(args.results, args.certificates)
    certificates = read_rows(args.certificates)
    if args.logs:
        records = list(collect(rows, certificates, args.logs))
        with args.routes.open("w", newline="") as out:
            writer = csv.writer(out, lineterminator="\n")
            writer.writerow(["model", "sha256", "route", "message"])
            writer.writerows(records)
    report(rows, certificates, read_rows(args.routes))
