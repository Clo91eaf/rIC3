"""Generate three untimed controls for the PALS / Problem12 composition.

Use aigtoaig to convert pals_lcr.3.ufo.BOUNDED-6.pals+Problem12_label01
to ASCII. Only this generator knows the layout of the original AAG.
"""

import argparse
from pathlib import Path


def generate(source, directory):
    directory.mkdir(exist_ok=True, parents=True)
    with source.open() as src:
        header = src.readline()
        if header.split() != 'aag 1574033 1604 432 0 1571997 1'.split():
            raise ValueError('unexpected composition header')
        _, size, inputs, latches, _, gates, _ = header.split()
        size, count = int(size), int(gates)
        ports = [src.readline() for _ in range(int(inputs))]
        registers = [list(map(int, src.readline().split())) for _ in range(int(latches))]
        bad = int(src.readline())
        start = src.tell()
        if (registers[:5] != [[3210, 3148056], [3212, 1], [3214, 3208, 3214],
                             [3216, 3206, 3216], [3218, 3204, 3218]]
                or bad != 3148066):
            raise ValueError('unexpected control registers or property')

        # Exchange two 32-bit words by renaming the corresponding variables
        # in the latch equations, reset values and gates. Omit optional names.
        rename = {}
        for x, y in zip(registers[5:37], registers[37:69]):
            for sign in (0, 1):
                a, b = x[0] ^ sign, y[0] ^ sign
                rename[a], rename[b] = b, a

        def renamed(row):
            return [rename.get(x, x) for x in row]

        with (directory / 'permuted.aag').open('x') as dst:
            dst.write(header)
            dst.writelines(ports)
            for row in sorted(map(renamed, registers)):
                print(*row, file=dst)
            print(bad, file=dst)
            for _ in range(count):
                print(*renamed(map(int, src.readline().split())), file=dst)

        # Make one additional transition legal from each loop to location
        # three. Keep both the initial states and the safety output intact.
        valid, driver = registers[0]
        for pc in (1, 2):
            extra = []

            def gate(x, y):
                z = (size + len(extra) + 1) * 2
                extra.append(f'{z} {max(x, y)} {min(x, y)}\n')
                return z

            term = valid
            for column, location in [(0, pc), (1, 3)]:
                for bit, row in enumerate(registers[2:5]):
                    high = (location >> (2 - bit)) & 1
                    term = gate(term, row[column] ^ (1 - high))
            replacement = gate(driver ^ 1, term ^ 1) ^ 1
            with (directory / f'exit{pc}.aag').open('x') as dst:
                print('aag', size + len(extra), inputs, latches, 0, count + len(extra), 1, file=dst)
                dst.writelines(ports)
                print(valid, replacement, file=dst)
                for row in registers[1:]:
                    print(*row, file=dst)
                print(bad, file=dst)
                src.seek(start)
                for _ in range(count):
                    dst.write(src.readline())
                dst.writelines(extra)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    generate(args.source, args.directory)
