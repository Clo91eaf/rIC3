"""Split one induction case into independently checked combinational queries.

The hints are untrusted. First check that the original output under the
case assumption forces every proposed equality. Any satisfying assignment
then survives substitution, even if a cycle leaves a free input. Finally
prove two sets of signals equal and check the remaining output with these
equalities substituted. None of the timed solvers reads this file.
"""

import gzip
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def read_aag(path):
    with path.open() as src:
        kind, *counts = src.readline().split()
        size, inputs, latches, outputs, count = map(int, counts)
        if (kind != 'aag' or latches or outputs != 1 or size != inputs + count
                or any(int(next(src)) != 2*i for i in range(1, inputs + 1))):
            raise ValueError("expected a dense combinational AAG")
        root = int(next(src))
        gates = []
        for i in range(inputs + 1, size + 1):
            x, a, b = map(int, next(src).split())
            if x != 2*i or not 0 <= min(a, b) <= max(a, b) < x:
                raise ValueError("gate order")
            gates.append((a, b))
    return inputs, gates, root


def emit(path, inputs, gates, root):
    with path.open('w') as out:
        print('aag', inputs + len(gates), inputs, 0, 1, len(gates), file=out)
        for k in range(1, inputs + 1):
            print(2*k, file=out)
        print(root, file=out)
        for k, (a, b) in enumerate(gates, inputs + 1):
            print(2*k, max(a, b), min(a, b), file=out)


def mismatch(gate, pairs):
    equal = 1
    for a, b in pairs:
        same = gate(gate(a, b ^ 1) ^ 1, gate(a ^ 1, b) ^ 1)
        equal = gate(equal, same)
    return equal ^ 1


def substitute(work, circuit, hints, *, assignment=()):
    inputs, original, root = circuit
    limit = 2 * (inputs + len(original)) + 1
    condition = hints['condition']
    if not 1 <= condition <= 2*inputs:
        raise ValueError("invalid case")
    repl = {}
    for x, y in hints['substitutions']:
        if x % 2 or not 2 <= x <= 2*inputs or not 0 <= y <= limit:
            raise ValueError("invalid substitution")
        repl[x//2] = y

    gates = original.copy()

    def gate(a, b):
        gates.append((a, b))
        return 2 * (inputs + len(gates))

    case = gate(root, condition)
    differs = mismatch(gate, ((2*k, v) for k, v in sorted(repl.items())))
    emit(work/'forced.aag', inputs, gates, gate(case, differs))

    # A control assignment restricts only this reduced case. The forced
    # query above must hold for every assignment, before specialization.
    for x, bit in assignment:
        if x % 2 or x // 2 in repl or not 2 <= x <= 2*inputs or bit not in (0, 1):
            raise ValueError("invalid control assignment")
        repl[x//2] = bit
    gates = []
    intern = {}
    mapped = {0: 0}

    def visit(edge):
        k = edge // 2
        if k not in mapped:
            if k <= inputs:
                # Stop at the original input if a dependency cycles back.
                mapped[k] = k*2
                if k in repl:
                    mapped[k] = visit(repl[k])
            else:
                a, b = original[k-inputs-1]
                x, y = sorted((visit(a), visit(b)))
                if x == 0 or x == (y ^ 1):
                    mapped[k] = 0
                elif x == 1 or x == y:
                    mapped[k] = y
                else:
                    if (x, y) not in intern:
                        intern[x, y] = gate(x, y)
                    mapped[k] = intern[x, y]
        return mapped[k] ^ (edge & 1)

    reduced = visit(root)
    return inputs, gates, reduced


def control_cases(tools, path, controls):
    """Prove input substitutions, then check every control valuation."""
    from itertools import product
    if not 1 <= len(set(controls)) == len(controls) <= 6:
        raise ValueError("expected one to six distinct control inputs")
    work = path.parent
    src = work/'control.aag'
    subprocess.run([tools/'aigtoaig', path, src], check=True)
    circuit = read_aag(src)
    inputs, original, root = circuit
    # Find pairs of clauses (x or !y) and (!x or y) in the conjunction.
    # Treat them as hints. The original miter must force every equality.
    stack = [root]
    seen = set()
    clauses = set()
    while stack:
        edge = stack.pop()
        if edge in seen or edge // 2 <= inputs:
            continue
        seen.add(edge)
        args = original[edge//2 - inputs - 1]
        if edge % 2:
            clauses.add(args)
        else:
            stack.extend(args)
    replacements = {}
    for a, b in sorted(clauses):
        if a % 2 or (a ^ 1, b ^ 1) not in clauses:
            continue
        # Opposite inputs of two excluded ANDs force a == !b.
        # Move the complemented edge to the right of the assignment.
        x, y = (a, b ^ 1) if a <= 2*inputs else (b, a ^ 1)
        x, y = x & ~1, y ^ (x & 1)
        if 2 <= x <= 2*inputs and x not in controls:
            replacements[x] = y
    hints = {'condition': 1, 'substitutions': list(replacements.items())}

    def prove(name):
        binary = work/(name + '.aig')
        subprocess.run([tools/'aigtoaig', work/(name + '.aag'), binary], check=True)
        cnf = subprocess.check_output([tools/'aigtocnf', '--no-pg', binary])
        result = subprocess.run([tools/'kissat', '-q'], input=cnf, stdout=subprocess.PIPE)
        if result.returncode != 20:
            raise ValueError(f"unproved {name}, Kissat status {result.returncode}")

    for i, bits in enumerate(product([0, 1], repeat=len(controls))):
        reduced = substitute(work, circuit, hints, assignment=zip(controls, bits))
        if i == 0:
            prove('forced')
            print('Verified substitutions', len(replacements), flush=True)
        emit(work/'case.aag', *reduced)
        prove('case')
        print('Verified control case', bits, flush=True)


def factor(work, circuit, hints):
    inputs, original, root = circuit
    selectors, bus, outputs = (hints[k] for k in ('selectors', 'bus', 'outputs'))
    size = inputs + len(original)
    if any(not 1 <= k <= size for pair in selectors + outputs for k in pair):
        raise ValueError("invalid signal pair")
    if any(not 1 <= k <= size for k in bus):
        raise ValueError("invalid data input")

    def build(name, n, pairs, mapped, replacements):
        gates = []

        def gate(a, b):
            gates.append((a, b))
            return 2 * (n + len(gates))

        def visit(edge):
            k = edge // 2
            if k not in mapped:
                if k in replacements:
                    mapped[k] = visit(2 * replacements[k])
                elif k <= inputs:
                    raise ValueError("incomplete cut")
                else:
                    a, b = original[k-inputs-1]
                    mapped[k] = gate(visit(a), visit(b))
            return mapped[k] ^ (edge & 1)

        if pairs is None:
            result = visit(root)
        else:
            result = mismatch(gate, ((visit(x*2), visit(y*2)) for x, y in pairs))
        emit(work/(name + '.aag'), n, gates, result)

    leaves = {k: k*2 for k in range(inputs+1)}
    build('selectors', inputs, selectors, leaves.copy(), {})
    # Check the cut outputs for all combinations of selector and bus values.
    cut = {0: 0}
    for i, group in enumerate(selectors + [[x] for x in bus], 1):
        for k in group:
            if k in cut:
                raise ValueError("overlapping cut inputs")
            cut[k] = i*2
    build('block', len(selectors) + len(bus), outputs, cut, {})
    if any(x <= inputs or x <= y for x, y in outputs):
        raise ValueError("expected backward replacements of internal gates")
    build('tail', inputs, None, leaves, dict(outputs))


def run(path, hints, tools, abc, work):
    sys.setrecursionlimit(100000)
    raw = work/'original.aag'
    subprocess.run([tools/'aigtoaig', path, raw], check=True)
    reduced = substitute(work, read_aag(raw), hints)
    if 'outputs' in hints:
        factor(work, reduced, hints)
        queries = ('forced', 'selectors', 'block', 'tail')
    else:
        emit(work/'tail.aag', *reduced)
        queries = ('forced', 'tail')
    for name in queries:
        print('Checking', name, flush=True)
        binary = work/(name + '.aig')
        subprocess.run([tools/'aigtoaig', work/(name + '.aag'), binary], check=True)
        if name == 'forced':
            cnf = work/'forced.cnf'
            with cnf.open('wb') as stream:
                subprocess.run([tools/'aigtocnf', '--no-pg', binary], stdout=stream, check=True)
            if subprocess.run([tools/'kissat', '-q', cnf], stdout=subprocess.PIPE).returncode != 20:
                raise ValueError("unproved substitutions")
            continue
        bdd = name == 'block'
        command = ('collapse -r -B 20000000; strash; sat' if bdd else '&get; &cec -m -C 50')
        log = subprocess.check_output(
            [abc, '-c', f'read_aiger {binary.name}; {command}'], cwd=work, text=True)
        print(log, end='', flush=True)
        expected = r'^UNSATISFIABLE\s' if bdd else r'^Networks are equivalent\.'
        if not re.search(expected, log, re.MULTILINE):
            raise ValueError(f"unproved {name}")


def check(path, case, hints_path):
    with gzip.open(hints_path) as src:
        hints = json.load(src)
    if hints['condition'] != case:
        raise ValueError("wrong case")
    tools = Path(os.environ['CERTIFAIGER_BIN']).resolve()
    with TemporaryDirectory() as tmp:
        run(path, hints, tools, os.environ['YOSYS_ABC'], Path(tmp))


if __name__ == '__main__':
    check(Path(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
