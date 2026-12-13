"""Generate the six local controls for the guarded arithmetic proof.

The input is fermat1-ll converted to ASCII with aigtoaig. These cases
do not belong to the timed suite. No solver code imports this module.
"""

import argparse
from pathlib import Path


def variants(source):
    lines = source.read_text().splitlines()
    if lines[0].split() != ['aag', '60286', '64', '234', '0', '59988', '1', '1']:
        raise ValueError('expected the original fermat1-ll AAG')
    # Keep the binary semantics. Discard optional names after renaming.
    lines = lines[:301 + 59988]
    for name, first, half in [('inputs', 1, 32), ('words', 65, 64), ('controls', 289, 5)]:
        def exchange(lit):
            index, sign = divmod(lit, 2)
            if first <= index < first + 2 * half:
                index = first + (index - first + half) % (2 * half)
            return 2 * index + sign

        out = lines.copy()
        for line in lines[65:299]:
            lhs, rhs, *initial = map(int, line.split())
            lhs = exchange(lhs)
            # An explicitly uninitialized latch refers to itself.
            out[lhs // 2] = ' '.join(map(str, [lhs, exchange(rhs), *map(exchange, initial)]))
        for i in (299, 300):
            out[i] = str(exchange(int(lines[i])))
        for i in range(301, len(lines)):
            lhs, a, b = map(int, lines[i].split())
            a, b = exchange(a), exchange(b)
            out[i] = f'{lhs} {max(a, b)} {min(a, b)}'
        yield name, out

    for name, register in [('err_r', 191), ('err_u', 126), ('err_a', 223)]:
        out = lines.copy()
        row = 65 + register
        lhs, rhs = map(int, out[row].split())
        out[row] = f'{lhs} {rhs ^ 1}'
        yield name, out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    for name, content in variants(args.source):
        with (args.directory / f'{name}.aag').open('x') as out:
            out.write('\n'.join(content) + '\n')
