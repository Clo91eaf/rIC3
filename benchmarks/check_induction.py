"""Check a fixed k-induction argument directly on a single-property ASCII AIGER circuit."""

import argparse
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def strengthen(predicate, latches, gates, m, bad):
    """Append a state predicate. Its inputs are the model latches in file order."""
    with predicate.open() as src:
        fmt, *nums = src.readline().split()
        if fmt != "aag" or not 5 <= len(nums) <= 9:
            raise ValueError("expected an ASCII AIGER state predicate")
        size, n, regs, outputs, count, *extra = map(int, nums)
        if (n != len(latches) or regs or outputs != 1 or count < 0
                or size != n + count or any(extra)):
            raise ValueError("expected a combinational predicate with one output")
        mapping = [0]
        for j, (cur, *_) in enumerate(latches, 1):
            if int(next(src)) != 2 * j:
                raise ValueError("predicate inputs must be in canonical order")
            mapping.append(cur)
        root = int(next(src))

        def translate(x):
            if not 0 <= x < 2 * len(mapping):
                raise ValueError("undefined predicate literal")
            return mapping[x // 2] ^ (x & 1)

        for j in range(count):
            z, a, b = map(int, next(src).split())
            if z != 2 * len(mapping):
                raise ValueError("predicate gates must be in canonical order")
            m += 1
            gates.append((2 * m, translate(a), translate(b)))
            mapping.append(2 * m)
        # The strengthened safety condition must still imply the original one.
        m += 1
        gates.append((2 * m, bad ^ 1, translate(root)))
        return m, 2 * m + 1


def check(aag, solver, k, predicate=None):
    """Emit independent SAT queries for the first violation and the induction step."""
    if k <= 0:
        raise ValueError("k must be positive")
    with aag.open() as source:
        fmt, *nums = source.readline().split()
        if fmt != "aag" or not 6 <= len(nums) <= 9:
            raise ValueError("expected an ASCII AIGER safety property")
        m, i, l, o, a, b, c, j, f = (list(map(int, nums)) + [0] * 3)[:9]
        if (o, b, j, f) != (0, 1, 0, 0) or m != i + l + a:
            raise ValueError("expected one bad state predicate and no other properties")
        inputs = [int(next(source)) for _ in range(i)]
        latches = [list(map(int, next(source).split())) for _ in range(l)]
        bad = int(next(source))
        constraints = [int(next(source)) for _ in range(c)]
        gates = [tuple(map(int, next(source).split())) for _ in range(a)]
    variables = inputs + [x[0] for x in latches] + [x[0] for x in gates]
    if variables != list(range(2, 2 * m + 1, 2)):
        raise ValueError("AIGER variables must be in canonical order")
    if any(len(row) not in (2, 3) for row in latches):
        raise ValueError("invalid latch declaration")
    if any(min(x, y) < 0 or max(x, y) >= z for z, x, y in gates):
        raise ValueError("invalid AND gate")
    if any(x < 0 or x > 2 * m + 1 for x in [bad, *constraints, *(row[1] for row in latches)]):
        raise ValueError("undefined literal")
    if predicate is not None:
        m, bad = strengthen(predicate, latches, gates, m, bad)

    # Index zero is reserved in DIMACS. Use one dedicated false variable.
    zero = m * (k + 1) + 1

    def lit(t, x):
        v = x // 2 + t * m if x >= 2 else zero
        return -v if x % 2 else v

    def clauses(depth):
        yield [-zero]
        if depth < k:
            for cur, _, *init in latches:
                bit = init[0] if init else 0
                if bit in (0, 1):
                    yield [lit(0, cur) if bit else -lit(0, cur)]
                elif bit != cur:
                    raise ValueError("unsupported initialization")
        for t in range(depth + 1):
            for out, left, right in gates:
                z, x, y = lit(t, out), lit(t, left), lit(t, right)
                yield [-z, x]
                yield [-z, y]
                yield [z, -x, -y]
            for x in constraints:
                yield [lit(t, x)]
            if t:
                for cur, nxt, *_ in latches:
                    x, y = lit(t, cur), lit(t - 1, nxt)
                    yield [x, -y]
                    yield [-x, y]
            # At depth k the start state is unrestricted. All previous
            # frames must be safe and the final frame must violate safety.
            yield [lit(t, bad) if t == depth else -lit(t, bad)]

    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "obligation.cnf"
        for d in range(k + 1):
            with path.open("w") as out:
                out.write(" " * 72 + "\n")
                for count, row in enumerate(clauses(d), 1):
                    out.write(" ".join(map(str, row)) + " 0\n")
                out.seek(0)
                out.write(f"p cnf {zero} {count}")
            result = subprocess.run([solver, path], stdout=subprocess.PIPE, text=True)
            if result.returncode != 20 or "s UNSATISFIABLE" not in result.stdout.splitlines():
                raise ValueError(f"check failed at {d} with exit {result.returncode}")
            print("step" if d == k else "base", d, "UNSAT", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("aag", type=Path)
    cli.add_argument("solver", help="path to a DIMACS SAT solver such as Kissat")
    cli.add_argument("k", type=int)
    cli.add_argument("--predicate", type=Path, help="strengthen safety with a latch-only AAG")
    args = cli.parse_args()
    check(args.aag, args.solver, args.k, args.predicate)
