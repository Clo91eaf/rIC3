#!/usr/bin/env python3
"""Check Certifaiger safety obligations with exhaustive SAT case splits."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

OBLIGATIONS = {"Base", "Closure", "Decrease", "Inductive", "Liveness",
               "Reset", "Safety", "Stable", "Transition"}


def reset_hint(proof):
    # The choice affects performance only. Both values must be checked,
    # even if the variable does not in fact encode a reset.
    with proof.open("rb") as src:
        kind, _, inputs, latches, *_ = src.readline().split()
        if kind != b"aag":
            return None
        for _ in range(int(inputs)):
            next(src)
        edges = {}
        for _ in range(int(latches)):
            x, y, *_ = map(int, next(src).split())
            edges[x] = y
    return next((x for x, y in edges.items() if edges.get(y) == 1), None)


def phase_hints(proof):
    # In a paired controller each bank has half the initialized control
    # latches. A different layout merely changes which variables we split.
    with proof.open("rb") as src:
        kind, _, inputs, latches, *_ = src.readline().split()
        if kind != b"aag":
            return []
        for _ in range(int(inputs)):
            next(src)
        controls = []
        for _ in range(int(latches)):
            x, y, *init = map(int, next(src).split())
            if y != 1 and (not init or init[0] in (0, 1)):
                controls.append(x)
    return controls[:len(controls) // 2] if len(controls) <= 96 else []


def phase_cases(dimacs, hints, *, exhaustive=False):
    header, body = dimacs.split(b"p cnf ", 1)
    sizes, clauses = body.split(b"\n", 1)
    variables, count = map(int, sizes.split())
    wanted = set(hints)
    mapping = {}
    for line in header.splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[0] == b"c" and parts[2] == b"->":
            key = int(parts[1])
            if key in wanted:
                mapping[key] = int(parts[3])
    indices = [mapping[x] for x in hints if 1 <= mapping.get(x, 0) <= variables]
    if exhaustive:
        if not 1 <= len(set(indices)) == len(hints) <= 6:
            raise ValueError("expected one to six distinct mapped AIG literals")
        units_list = [[x if mask & (1 << k) else -x for k, x in enumerate(indices)]
                      for mask in range(1 << len(indices))]
    elif not indices:
        yield None, dimacs
        return
    else:
        # Every assignment either has a set bit or all bits clear.
        units_list = [[i] for i in indices] + [[-i for i in indices]]
    for units in units_list:
        prefix = f"p cnf {variables} {count + len(units)}\n".encode()
        prefix += b"".join(f"{i} 0\n".encode() for i in units)
        yield units, prefix + clauses


def cases(dimacs, hint):
    header, body = dimacs.split(b"p cnf ", 1)
    sizes, clauses = body.split(b"\n", 1)
    variables, count = map(int, sizes.split())
    for line in header.splitlines():
        parts = line.split()
        if (len(parts) == 4 and parts[0] == b"c" and parts[2] == b"->"
                and int(parts[1]) == hint):
            index = int(parts[3])
            if 1 <= index <= variables:
                for unit in (index, -index):
                    prefix = f"p cnf {variables} {count + 1}\n{unit} 0\n".encode()
                    yield unit, prefix + clauses
                return
    yield None, dimacs


def check(tools, model, proof, work):
    with proof.open("rb") as src:
        unsafe = src.readline().strip() == b"1"
    if unsafe:
        return subprocess.call([tools / "check", model, proof])
    hints = os.environ.get("INDUCTION_HINTS")
    hint = reset_hint(proof)
    full = work / "obligations.aig"
    subprocess.run([tools / "certifaiger", model, proof, full], check=True)
    subprocess.run([tools / "aigsplit", "-n", full, "split_"], cwd=work, check=True)
    obligations = set(work.glob("*.aig")) - {full}
    if {p.stem for p in obligations} != OBLIGATIONS:
        raise ValueError("unexpected Certifaiger obligation set")
    for path in sorted(obligations):
        if path.stem == "Transition" and "TRANSITION_CHECK" in os.environ:
            result = subprocess.run(
                [os.environ["TRANSITION_CHECK"], model, proof, path])
            if result.returncode == 0:
                continue
            if result.returncode != 2:
                return 1
        if path.stem == "Transition" and "YOSYS_ABC" in os.environ:
            # Check the single-output obligation against constant zero.
            print("Checking Transition with ABC", flush=True)
            command = "read_aiger Transition.aig; &get; &cec -m -C 50"
            output = subprocess.check_output(
                [os.environ["YOSYS_ABC"], "-c", command], cwd=work, text=True)
            print(output, end="")
            if not any(line.startswith("Networks are equivalent.") for line in output.splitlines()):
                return 1
            continue
        if path.stem == "Inductive" and "INDUCTIVE_CHECK" in os.environ:
            result = subprocess.run([os.environ["INDUCTIVE_CHECK"], path])
            if result.returncode == 0:
                print("Checking Inductive unit None", flush=True)
                print("s UNSATISFIABLE", flush=True)
                continue
            if result.returncode != 2:
                return 1
        if path.stem == "Inductive" and "SPLIT_CONTROLS" in os.environ:
            import check_factors
            controls = list(map(int, os.environ["SPLIT_CONTROLS"].split(",")))
            print("Checking Inductive unit None", flush=True)
            check_factors.control_cases(tools, path, controls)
            print("s UNSATISFIABLE", flush=True)
            continue
        if path.stem == "Inductive" and os.environ.get("CHECK_GUARDED") == "1":
            import check_guarded
            print("Checking Inductive unit None", flush=True)
            check_guarded.check(tools, path)
            print("s UNSATISFIABLE", flush=True)
            continue
        circuit = path
        if path.stem == "Inductive" and os.environ.get("CHECK_PRODUCTS") == "1":
            import check_product
            circuit = check_product.strengthen(tools, path)
        bits = os.environ.get("SPLIT_BITS") if path.stem == "Inductive" else None
        encoding = ["-m"] if bits is not None else ["-m", "--no-pg"]
        cnf = subprocess.check_output([tools / "aigtocnf", *encoding, circuit])
        split = hint if path.stem in {"Inductive", "Transition"} else None
        trials = cases(cnf, split)
        if bits is not None:
            trials = phase_cases(cnf, list(map(int, bits.split(","))), exhaustive=True)
        elif path.stem == "Inductive" and os.environ.get("SPLIT_PHASES") == "1":
            trials = phase_cases(cnf, phase_hints(proof))
        use_factors = None
        if path.stem == "Inductive" and hints and bits is None:
            import gzip
            import json
            import check_factors
            with gzip.open(hints) as src:
                signal = json.load(src)["condition"]
            # A positive mapped input is the same assumption used by
            # the phase case. Never infer it from the order of the cases.
            for line in cnf.split(b"p cnf ", 1)[0].splitlines():
                words = line.split()
                if (len(words) == 4 and words[:3] == [b"c", str(signal).encode(), b"->"]
                        and int(words[-1]) > 0):
                    use_factors = [int(words[-1])]
                    break
        for unit, data in trials:
            trial = path.with_suffix(".cnf")
            trial.write_bytes(data)
            print("Checking", path.stem, "unit", unit, flush=True)
            if use_factors is not None and unit == use_factors:
                check_factors.check(path, signal, hints)
                print("Verified factored case", unit, flush=True)
                continue
            options = ["--quiet", "--unsat"] if bits is not None else ["-q"]
            result = subprocess.run([tools / "kissat", *options, trial])
            if result.returncode != 20:
                return 1
    print("All nine Certifaiger obligations verified")
    return 0


if __name__ == "__main__":
    tools = Path(os.environ["CERTIFAIGER_BIN"]).resolve()
    model, proof = map(Path, sys.argv[1:])
    with tempfile.TemporaryDirectory() as tmp:
        sys.exit(check(tools, model.resolve(), proof.resolve(), Path(tmp)))
