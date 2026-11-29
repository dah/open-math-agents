"""Check the extremal-triples output against witnesses and small exhaustive searches."""

import argparse
from pathlib import Path


def progressions(mask, n, length):
    count = 0
    for d in range(1, (n - 1) // (length - 1) + 1):
        starts = mask
        for i in range(1, length):
            starts &= mask >> (i * d)
        count += starts.bit_count()
    return count


def exhaustive(n):
    best, number, lo, hi = 0, 0, 0, 0
    for mask in range(1 << n):
        size = mask.bit_count()
        if size < best or progressions(mask, n, 4):
            continue
        triples = progressions(mask, n, 3)
        if size > best or number == 0:
            best, number, lo, hi = size, 1, triples, triples
        else:
            number += 1
            lo, hi = min(lo, triples), max(hi, triples)
    return best, number, lo, hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    parser.add_argument('--exhaustive-through', type=int, default=20)
    parser.add_argument('--oeis', type=Path, help='local copy of the A003003 b-file')
    args = parser.parse_args()
    sizes = {}
    if args.oeis:
        for line in args.oeis.read_text().splitlines():
            fields = line.split()
            if fields and fields[0].isdigit():
                sizes[int(fields[0])] = int(fields[1])

    rows = args.table.read_text().splitlines()[1:]
    if not rows:
        raise ValueError('empty result table')
    for expected_n, row in enumerate(rows, start=1):
        fields = row.split()
        n, size, number, lo, hi = map(int, fields[:5])
        if n != expected_n or len(fields) != 7 or number < 1 or lo > hi:
            raise ValueError(f'invalid row for n={expected_n}')
        if args.oeis and sizes.get(n) != size:
            raise ValueError(f'n={n} disagrees with A003003')
        for field, triples in zip(fields[5:], (lo, hi)):
            mask = int(field, 16)
            if (mask < 0 or mask.bit_length() > n or mask.bit_count() != size
                    or progressions(mask, n, 4) or progressions(mask, n, 3) != triples):
                raise ValueError(f'invalid witness at n={n}')
        if n <= args.exhaustive_through and exhaustive(n) != (size, number, lo, hi):
            raise ValueError(f'exhaustive search disagrees at n={n}')
    print(f'Checked both witnesses for all {len(rows)} lengths and enumerated all masks'
          f' through n={min(len(rows), args.exhaustive_through)}.')


if __name__ == '__main__':
    main()
