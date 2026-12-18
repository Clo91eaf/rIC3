#!/usr/bin/env python3
"""Compare two rIC3 ASCII safety certificates with a shared transition circuit.

This checks equivalence to a reference. The reference itself still needs
an independent certificate check against the original model.
"""

import argparse
import hashlib
import subprocess
from pathlib import Path


def parse(data):
    lines = data.splitlines()
    kind, *sizes = lines[0].split()
    if kind != b"aag" or len(sizes) != 6:
        raise ValueError("expected an ASCII AIG with one bad output")
    maximum, inputs, latches, outputs, gates, bads = map(int, sizes)
    width = inputs + latches
    end = width + gates + 2
    if (outputs, bads) != (0, 1) or maximum != width + gates or len(lines) < end:
        raise ValueError("unsupported AIG dimensions")
    interface = lines[1:width + 1]
    drivers = []
    for i, line in enumerate(interface, 1):
        lhs, *args = map(int, line.split())
        if lhs != 2 * i or len(args) not in ((0,) if i <= inputs else (1, 2)):
            raise ValueError("expected consecutive inputs and latches")
        drivers.extend(args)
    bad = int(lines[width + 1])
    if not 0 <= bad <= 2 * maximum + 1:
        raise ValueError("bad output outside the circuit")
    return (inputs, latches, interface, lines[end:]), drivers, bad, lines[width + 2:end]


def comparison(reference, candidate):
    left, drivers, a, old = parse(reference)
    right, _, b, new = parse(candidate)
    if left != right:
        raise ValueError("different interfaces, latch equations or annotations")
    width = left[0] + left[1]
    common = 0
    while common < min(len(old), len(new)) and old[common] == new[common]:
        common += 1
    shared = width + common
    if any(x < 0 or x // 2 > shared for x in drivers):
        raise ValueError("reset or next state depends on an unshared gate")

    # Variable 1 encodes AIG constant zero. Give both copies the same
    # input, latch and shared gate variables, then separate their tails.
    ids = {0: 1}
    clauses = [(-1,)]

    def literal(x):
        v = ids.setdefault(x // 2, len(ids) + 1)
        return -v if x & 1 else v

    shift = len(old) - common
    cutoff = width + len(old)

    def second(x):
        return x if x // 2 <= shared else x + 2 * shift

    b = second(b)
    pending = [a, b]
    visited = set()
    while pending:
        i = pending.pop() // 2
        if i <= width or i in visited:
            continue
        visited.add(i)
        j = i - shift if i > cutoff else i
        gate = (new if i > cutoff else old)[j - width - 1]
        out, x, y = map(int, gate.split())
        if out != 2 * j or min(x, y) < 0 or max(x, y) >= out:
            raise ValueError("expected gates in topological order")
        if i > cutoff:
            x, y = second(x), second(y)
        pending.extend((x, y))
        z, u, v = map(literal, (2 * i, x, y))
        clauses.extend(((-z, u), (-z, v), (z, -u, -v)))
    a, b = literal(a), literal(b)
    return len(ids), clauses, [(a, -b), (-a, b)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--kissat", default="kissat")
    args = parser.parse_args()
    old, new = args.reference.read_bytes(), args.candidate.read_bytes()
    print("reference", hashlib.sha256(old).hexdigest())
    print("candidate", hashlib.sha256(new).hexdigest())
    size, clauses, queries = comparison(old, new)
    print("variables", size)
    body = "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    equivalent = True
    for x, y in queries:
        data = f"p cnf {size} {len(clauses) + 2}\n{x} 0\n{y} 0\n" + body
        proc = subprocess.run([args.kissat, "--quiet", "--unsat"], input=data.encode(),
                              stdout=subprocess.PIPE)
        if proc.returncode not in (10, 20):
            raise RuntimeError(f"Kissat exited with {proc.returncode}")
        equivalent &= proc.returncode == 20
        print(x, y, "UNSAT" if proc.returncode == 20 else "SAT")
    return 0 if equivalent else 1


if __name__ == "__main__":
    raise SystemExit(main())
