"""Prove a Certifaiger induction obligation by checking guarded word equalities.

Remove three word comparisons from the SAT problem. For every potential
counterexample, derive a clause that holds for every *actual* satisfying
assignment of the obligation. Only UNSAT of the resulting relaxation
discharges the check. No variable numbers or arithmetic hints from rIC3
are used.
"""

import subprocess
from functools import lru_cache

from check_factors import read_aag
"""Verify implications between two word equalities under a cube of signal values."""
from check_product import MOD, difference


def comparisons(gates):
    # Every positive root we report is an AND of the listed XNORs.
    # Bit order need not be canonical, but every comparison must occur.
    found = {}
    for var, (a, b) in gates.items():
        x = 2 * var
        if a in found and b in found:
            if len(found[a]) + len(found[b]) <= 64:
                found[x] = found[a] + found[b]
        elif a % 2 and b % 2 and a // 2 in gates and b // 2 in gates:
            u, v = gates[a // 2]
            if gates[b // 2] == (u ^ 1, v ^ 1):
                found[x] = [(u ^ 1, v)]
    return found


def reduce_under(gates, bits, assumptions):
    """Return the scaled word difference modulo 2**64.

    Under the assumptions each replacement wire equals the original.
    Scaling by 2**(64-width) makes a zero residue equivalent to equality
    even when the comparator does not use all 64 columns.
    """
    if not 0 < len(bits) <= 64:
        raise ValueError('invalid width')
    fixed = {x // 2: 1 ^ (x % 2) for x in assumptions}
    if 0 in fixed or any(fixed[x // 2] == x % 2 for x in assumptions):
        raise ValueError('invalid assumption')
    def rewrite(x):
        return fixed.get(x // 2, x & ~1) ^ (x % 2)

    reduced = {}
    for node, (u, v) in gates.items():
        if node in fixed:
            continue
        a, b = rewrite(u), rewrite(v)
        if a == 0 or b == 0 or a == b ^ 1:
            fixed[node] = 0
        elif a == 1 or a == b:
            fixed[node] = b
        elif b == 1:
            fixed[node] = a
        else:
            reduced[node] = a, b
    cols = [(0, 0)] * (64 - len(bits))
    cols.extend((rewrite(a), rewrite(b)) for a, b in bits)
    return difference(reduced, cols)


def implication(lhs, rhs):
    return not rhs or lhs == rhs or {k: -v % MOD for k, v in lhs.items()} == rhs


def substitutions(root, gates, inputs, tests):
    """Use only equalities forced by the positive AND factors of root."""
    pending = [root]
    seen = set()
    result = {}
    while pending:
        x = pending.pop()
        if x in seen or x % 2 or x // 2 not in gates:
            continue
        seen.add(x)
        if len(tests.get(x, ())) != 1:
            pending.extend(gates[x // 2])
            continue
        (a, b), = tests[x]
        if not 1 <= b // 2 <= inputs:
            a, b = b, a
        if 1 <= b // 2 <= inputs:
            result[b // 2] = a ^ (b % 2)
    return result


def cone(root, gates):
    seen = set()
    pending = [root // 2]
    while pending:
        node = pending.pop()
        if node in seen:
            continue
        seen.add(node)
        if node in gates:
            pending.extend(x // 2 for x in gates[node])
    return seen


def selectors(roots, gates):
    """Propose mux controls. The polynomial checks validate each proposal."""
    seen = set()
    pending = [x // 2 for x in roots]
    while pending:
        v = pending.pop()
        if v in seen or v not in gates:
            continue
        seen.add(v)
        a, b = gates[v]
        if a % 2 and b % 2 and a // 2 in gates and b // 2 in gates:
            p, q = gates[a // 2]
            r, s = gates[b // 2]
            if {p ^ 1, q ^ 1} == {r, s}:
                continue
            if p ^ 1 in (r, s) or q ^ 1 in (r, s):
                if p ^ 1 not in (r, s):
                    p, q = q, p
                yield p // 2
                pending.extend((q // 2, (s if r == p ^ 1 else r) // 2))
                continue
        pending.extend((a // 2, b // 2))


def replace_inputs(gates, bits, forced):
    """Copy the DAG so even cyclic input equalities give sound substitutions."""
    offset = max(gates) + 1

    def sub(x):
        v = x // 2
        if v in forced:
            return forced[v] ^ (x % 2)
        return x + 2 * offset if v in gates else x

    expanded = gates.copy()
    for v, (a, b) in gates.items():
        expanded[v + offset] = sub(a), sub(b)
    return expanded, [(sub(a), sub(b)) for a, b in bits]


def relaxed(gates, root, omit):
    const = max(gates) + 1

    def literal(x):
        v = x // 2 or const
        return -v if x % 2 else v

    yield [-const]
    yield [literal(root)]
    for v, (a, b) in gates.items():
        if 2 * v in omit:
            continue
        a, b = literal(a), literal(b)
        yield [-v, a]
        yield [-v, b]
        yield [v, -a, -b]


def dimacs(clauses):
    return ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses)


def check(tools, path):
    src = path.with_suffix('.aag')
    subprocess.run([tools / 'aigtoaig', path, src], check=True)
    inputs, raw, root = read_aag(src)
    gates = dict(enumerate(raw, inputs + 1))
    if not gates or not 0 <= root <= 2 * max(gates) + 1:
        raise ValueError('invalid obligation')
    tests = comparisons(gates)
    forced = substitutions(root, gates, inputs, tests)
    used = cone(root, gates)
    # Ordering and widths select a template only. Each implication below
    # uses the actual comparator bits and the exact guards in its clause.
    total, final, after = [x for x, bits in tests.items()
                           if x // 2 in used and len(bits) == 62]
    start = min(cone(total, gates) - gates.keys() - {0})
    if not 226 <= len(forced) <= 240 or start + len(forced) - 1 > inputs:
        raise ValueError('unsupported data and control layout')
    registers = [forced[k] for k in sorted(forced)[:224]]
    controls = sorted(set(selectors(registers, gates)))
    controls.extend(range(start + 224, start + len(forced)))
    odd = (start + 63, start + 127)
    zero = odd + tuple(-x for x in range(start + 128, start + 192))
    expanded, successor = replace_inputs(gates, tests[after], forced)

    @lru_cache(maxsize=16)
    def polynomial(x, cube):
        fixed = [2 * abs(l) + (l < 0) for l in cube]
        if x == after:
            return reduce_under(expanded, successor, fixed)
        return reduce_under(gates, tests[x], fixed)

    if not implication(polynomial(total, zero), polynomial(final, zero)):
        raise ValueError('unproved exit')
    lemmas = [[-(total // 2), final // 2, *(-v for v in zero)]]
    body = dimacs(relaxed(gates, root, {total, final, after}))
    cnf = path.with_suffix('.cnf')
    for _ in range(16):
        data = body + dimacs(lemmas)
        header = f'p cnf {max(gates)+1} {data.count(chr(10))}\n'
        cnf.write_text(header + data)
        run = subprocess.run([tools / 'kissat', '-q', cnf], capture_output=True, text=True)
        if run.returncode == 20:
            print('Verified guarded equalities', len(lemmas), flush=True)
            return
        if run.returncode != 10:
            raise ValueError('SAT check failed')
        model = {int(x) for line in run.stdout.splitlines()
                 if line.startswith('v ') for x in line.split()[1:]}
        use = total // 2 in model and all(x in model for x in odd)
        guard = tuple(x if x in model else -x for x in controls) + (odd if use else ())
        diff = polynomial(after, guard)
        clause = [after // 2, *(-v for v in guard)]
        if diff:
            if not use or not implication(polynomial(total, odd), diff):
                raise ValueError('unproved update')
            clause.append(-(total // 2))
        lemmas.append(clause)
    raise ValueError('guard budget exhausted')

