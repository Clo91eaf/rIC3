"""Discharge arithmetic lemmas on the actual Certifaiger induction circuit.

The checker uses only the generated single-output AIG. It does not trust
signal numbers, register names, or the solver's polynomial. The result is
the same obligation conjoined with independently verified tautologies.
"""

import subprocess
from collections import Counter


MOD = 1 << 64


def difference(gates, comparisons):
    # A bucket indexed by the greatest variable of a monomial. Reducing
    # a bucket only adds terms to strictly earlier buckets. Complements
    # are expanded as 1-u in the Boolean quotient ring.
    buckets = {}
    result = Counter()

    def emit(term, coefficient):
        if 0 in term:
            return
        indices = frozenset(term)
        key = max(indices, default=0)
        dest = buckets.setdefault(key, Counter()) if key in gates else result
        dest[indices] += coefficient

    for bit, (left, right) in enumerate(comparisons):
        for wire, weight in ((left, 1 << bit), (right, -(1 << bit))):
            if wire % 2:
                emit([], weight)
                weight = -weight
            emit([wire // 2], weight)
    for node in reversed(gates):
        if node not in buckets:
            continue
        a, b = gates[node]
        for term, coef in buckets.pop(node).items():
            if not coef % MOD:
                continue
            rest = term - {node}
            # Multiply the remaining monomial by each of the two inputs.
            terms = [(rest, coef % MOD)]
            for wire in (a, b):
                products = [(m | {wire // 2}, -c if wire % 2 else c) for m, c in terms]
                terms = products + (terms if wire % 2 else [])
            for product, weight in terms:
                emit(product, weight)
    return {t: v % MOD for t, v in result.items() if v % MOD}


def expected(x, y, z):
    # 1 - x + sign_extend(z) * (x-y), all numbers little endian.
    p = Counter({frozenset(): 1})
    for i, (a, b) in enumerate(zip(x, y)):
        p[frozenset([a])] -= 1 << i
        for j, c in enumerate(z):
            weight = (-1 if j == 31 else 1) << (i + j)
            p[frozenset([a, c])] += weight
            p[frozenset([b, c])] -= weight
    return {t: v % MOD for t, v in p.items() if v % MOD}


def matches(gates):
    widths = {}
    bits = {}
    for node, (a, b) in gates.items():
        if a % 2 and b % 2 and a // 2 in gates and b // 2 in gates:
            u, v = gates[a // 2]
            if gates[b // 2] == (u ^ 1, v ^ 1):
                # !((u & v) | (!u & !v)) holds exactly when !u == v.
                bits[2 * node] = [(u ^ 1, v)]
                widths[2 * node] = 1
        if a in widths and b in widths and widths[a] + widths[b] <= 64:
            widths[2 * node] = widths[a] + widths[b]
            bits[2 * node] = bits[a] + bits[b]
        if widths.get(2 * node) != 64:
            continue
        leaves = set()
        visit = [node]
        seen = set()
        while visit:
            var = visit.pop()
            if var in seen:
                continue
            seen.add(var)
            if var in gates:
                visit.extend(l // 2 for l in gates[var])
            elif var:
                leaves.add(var)
        if len(leaves) in (128, 160, 256):
            yield 2 * node, sorted(leaves, reverse=True), difference(gates, bits[2 * node])


def accumulator(a, b, z, x=(), y=()):
    # Expand signed operands explicitly to 64 bits, including all copies
    # of the sign bit. This also handles the column where both signs meet.
    p = Counter()
    for i, bit in enumerate(z):
        p[frozenset([bit])] += 1 << i
    for left, right, sign in ((a + a[-1:] * 32, b + b[-1:] * 32, -1), (x, y, 1)):
        for i, u in enumerate(left):
            for j, v in enumerate(right[:64-i]):
                p[frozenset([u, v])] += sign << (i+j)
    return {t: v % MOD for t, v in p.items() if v % MOD}


def strengthen(tools, path):
    src = path.with_suffix(".aag")
    subprocess.run([tools / "aigtoaig", path, src], check=True)
    lines = src.read_text().splitlines()
    tag, m, inputs, latches, outputs, count = lines[0].split()
    if tag != "aag" or (latches, outputs) != ("0", "1"):
        raise ValueError("expected a combinational obligation")
    output_row = 1 + int(inputs)
    output = int(lines[output_row])
    gates = {}
    gate_lines = lines[output_row + 1:output_row + 1 + int(count)]
    for row in gate_lines:
        lhs, a, b = map(int, row.split())
        if lhs % 2 or not lhs > a >= b >= 0 or lhs // 2 != int(inputs) + len(gates) + 1:
            raise ValueError("noncanonical AND")
        gates[lhs // 2] = a, b
    if len(gates) != int(count) or int(m) != int(inputs) + len(gates):
        raise ValueError("invalid header")

    def conjunction(*terms):
        result = 1
        for term in terms:
            lhs = 2 * (int(inputs) + len(gate_lines) + 1)
            gate_lines.append(f"{lhs} {max(result, term)} {min(result, term)}")
            result = lhs
        return result

    def xor(a, b):
        return conjunction(conjunction(a, b) ^ 1, conjunction(a ^ 1, b ^ 1) ^ 1)

    equalities = {}
    sums = []
    for comparator, ordered, polynomial in matches(gates):
        # The ordering suggests candidates only. Check every coefficient.
        if len(ordered) != 160:
            a, b, z = ordered[:32], ordered[32:64], ordered[-64:]
            x, y = ordered[64:128], ordered[128:192]
            if len(ordered) == 128:
                x, y = [], []
            target = accumulator(a, b, z, x, y)
            if polynomial not in (target, {k: -v % MOD for k, v in target.items()}):
                continue
            key = tuple(a + b + z)
            print("Verified accumulator comparison", comparator, flush=True)
            if x:
                sums.append((comparator, key, a, b, z, x, y))
            else:
                equalities.setdefault(key, []).append(comparator)
            continue
        x, y, z = ordered[:64], ordered[64:128], ordered[128:]
        if polynomial != expected(x, y, z):
            continue
        print("Verified product comparison", comparator, flush=True)
        # The checked polynomial vanishes at x=y=1, and also at
        # y=sign_extend(z), x=y+1. No other input is restricted.
        one = [2 * var ^ (i != 0) for word in (x, y) for i, var in enumerate(word)]
        successor = []
        carry = 1
        for a, b, c in zip(x, y, z + [z[-1]] * 32):
            successor.append(xor(2 * b, 2 * c) ^ 1)
            successor.append(xor(2 * a, xor(2 * c, carry)) ^ 1)
            carry = conjunction(2 * c, carry)
        for condition in (one, successor):
            output = conjunction(output, conjunction(conjunction(*condition), comparator ^ 1) ^ 1)
    def equal(word, wires):
        return conjunction(*(xor(2 * bit, wire) ^ 1
                             for bit, wire in zip(word, wires, strict=True)))

    def wires(word):
        return [2 * bit for bit in word]

    def imply(antecedent, consequent):
        nonlocal output
        output = conjunction(output, conjunction(antecedent, consequent ^ 1) ^ 1)

    for total, key, a, b, z, x, y in sums:
        # Entry and exit of a shift-and-add multiplication loop.
        imply(conjunction(equal(z, [0] * 64), equal(x, wires(a + a[-1:] * 32)),
                          equal(y, wires(b + b[-1:] * 32))), total)
        for final in equalities.get(key, []):
            imply(conjunction(total, equal(y, [0] * 64)), final)
        # z + x*y = (z + x*(y & 1)) + (2*x)*(y >> 1) modulo 2^64.
        carry = 0
        updated = []
        for u, v in zip(wires(z), wires(x)):
            add = conjunction(v, 2 * y[0])
            parity = xor(u, add)
            updated.append(xor(parity, carry))
            carry = conjunction(conjunction(u, add) ^ 1,
                                conjunction(parity, carry) ^ 1) ^ 1
        for after, _, na, nb, nz, nx, ny in sums:
            if after != total:
                imply(conjunction(total, equal(na, wires(a)), equal(nb, wires(b)),
                                  equal(nz, updated), equal(nx, [0] + wires(x[:-1])),
                                  equal(ny, wires(y[1:]) + [0])), after)
    header = f"aag {int(inputs) + len(gate_lines)} {inputs} 0 1 {len(gate_lines)}"
    out = path.with_name("strengthened.aag")
    out.write_text("\n".join([header, *lines[1:output_row], str(output), *gate_lines]) + "\n")
    binary = out.with_suffix(".aig")
    subprocess.run([tools / "aigtoaig", out, binary], check=True)
    return binary
