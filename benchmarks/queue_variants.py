"""Reproduce queue regression cases from cv32e40x-p524, p530 or xepic_a12 in ASCII AIGER.

Two cases permute primary inputs and latches independently. The other
cases change a signal or add an error during reset release. The original
clock and environment constraints remain intact. These are extra checks
outside the 330 timed models.
"""

import argparse
import random
from pathlib import Path


def variants(source):
    lines = source.read_text().splitlines()
    decoder = lines[0].split() == "aag 67761 487 6573 0 60701 1 18".split()
    slots = lines[0].split() == "aag 13751 1022 1137 0 11592 1 71".split()
    if not slots and not decoder and lines[0].split() != "aag 67770 488 6573 0 60709 1 18".split():
        raise ValueError("expected the original cv32e40x-p524, p530 or xepic_a12 AAG")
    _, _, inputs, latches, _, gates, bad, constraints = lines[0].split()
    inputs, latches = int(inputs), int(latches)
    start = 1 + inputs
    first_gate = start + latches + int(bad) + int(constraints)
    lines = lines[:first_gate + int(gates)]
    for seed in [101, 204]:
        rng = random.Random(seed)
        mapping = [0] + rng.sample(range(1, start), inputs)
        mapping.extend(rng.sample(range(start, start + latches), latches))

        def rename(literal):
            v, sign = divmod(literal, 2)
            return 2 * mapping[v] + sign if v < len(mapping) else literal

        out = lines.copy()
        for row in lines[start:start + latches]:
            lhs, rhs, *initial = map(rename, map(int, row.split()))
            out[lhs // 2] = " ".join(map(str, [lhs, rhs, *initial]))
        for j in range(start + latches, first_gate):
            out[j] = str(rename(int(lines[j])))
        for j in range(first_gate, len(lines)):
            lhs, x, y = map(rename, map(int, lines[j].split()))
            out[j] = f"{lhs} {max(x, y)} {min(x, y)}"
        yield f"permuted-{seed}", out

    if slots:
        # Preserve the slot logic but break safety at reset, one step
        # later, or when the guarded comparison first becomes active.
        for label, old, new in [
            ("reset-error", "3720 13125 1", "3720 13125"),
            ("update-error", "3720 13125 1", "3720 13124 1"),
            ("reversed-comparison", "13124 13123 10124", "13124 13122 10124"),
            ("counter-error", "4178 26171", "4178 26170"),
        ]:
            out = lines.copy()
            out[lines.index(old)] = new
            yield label, out
        return

    if decoder:
        # Keep the decoder intact but assert bad as reset is released.
        # The delayed reset latch is clear again in steady operation.
        if lines[2210].split() != ["4420", "485"] or lines[start + latches] != "135478":
            raise ValueError("unexpected reset delay or property")
        out = lines.copy()
        out[0] = "aag 67763 487 6573 0 60703 1 18"
        out[start + latches] = "135527"
        out.extend(["135524 4420 484", "135526 135525 135479"])
        yield "reset-release", out
        return

    # Complement one fanin without changing the latch or gate numbering.
    for name, lhs, x, y in [
        ("inverted-input", 57292, 14934, 6771),
        ("reversed-guard", 135496, 57298, 43409),
        ("invert-valid", 43404, 14934, 4607),
        ("invert-hold", 43402, 14935, 2691),
    ]:
        j = first_gate + lhs // 2 - (start + latches)
        if lines[j].split() != list(map(str, [lhs, x, y])):
            raise ValueError(f"unexpected fanins at {lhs}")
        out = lines.copy()
        out[j] = f"{lhs} {x} {y ^ 1}"
        yield name, out

    # The other input of the final AND can expose an initial violation.
    j = first_gate + 67748 - (start + latches)
    out = lines.copy()
    out[j] = "135496 57299 43409"
    yield "reversed-error", out

    # Bad also holds when reset is released after being asserted. This
    # event is absent in steady operation. A proof must cover the prefix.
    if lines[start + 1820].split() != ["4618", "491"] or lines[start + latches] != "135496":
        raise ValueError("unexpected reset delay or property")
    out = lines.copy()
    out[0] = "aag 67772 488 6573 0 60711 1 18"
    out[start + latches] = "135545"
    out.extend(["135542 4618 490", "135544 135543 135497"])
    yield "reset-release", out


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("directory", type=Path)
    args = cli.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    for name, rows in variants(args.source):
        with (args.directory / (name + ".aag")).open("x") as f:
            f.write("\n".join(rows) + "\n")
