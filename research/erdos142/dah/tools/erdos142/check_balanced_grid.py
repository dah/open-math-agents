"""Search prime square grids for subsets containing no balanced subset."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import product


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def reflect(row, center, p):
    return sum(1 << ((2 * center - x) % p) for x in members(row))


def rotate(row, distance, p):
    return sum(1 << ((x + distance) % p) for x in members(row))


def canonical_pair(upper, lower, p):
    images = []
    for shift in range(p):
        a, b = rotate(upper, shift, p), rotate(lower, -shift, p)
        images.extend(((a, b), (b, a)))
    return min(images) == (upper, lower)


def midpoint_table(p):
    inverse_two = (p + 1) // 2
    table = []
    for a in range(p * p):
        row = []
        for b in range(p * p):
            x = (a % p + b % p) * inverse_two % p
            y = (a // p + b // p) * inverse_two % p
            row.append(1 << (p * y + x))
        table.append(row)
    return table


def contains_balanced_subset(mask, table):
    while mask:
        midpoints = 0
        points = list(members(mask))
        for i, a in enumerate(points):
            for b in points[:i]:
                midpoints |= table[a][b]
        remaining = mask & midpoints
        if remaining == mask:
            return True
        mask = remaining
    return False


def search(p, target):
    # An exposed point on a row leaves at most one choice from each reflected pair.
    rows = [row for row in range(1 << p) if row.bit_count() <= (p + 1) // 2]
    anchors = [row for row in rows if row & 3 == 3 and not
               ((row ^ 1) & reflect(row ^ 1, 0, p) or (row ^ 3) & reflect(row ^ 3, 1, p))]
    pairs = defaultdict(list)
    for upper, lower in product(rows, repeat=2):
        if not upper & (reflect(lower, 0, p) | reflect(lower, 1, p)):
            pairs[upper.bit_count() + lower.bit_count()].append((upper, lower))
    moves = (p - 1) // 2
    table = midpoint_table(p)
    tested = 0

    def complete(y, mask, remaining, cap):
        nonlocal tested
        if y > moves:
            if remaining == 0:
                tested += 1
                if not contains_balanced_subset(mask, table):
                    return mask
            return None
        smallest = max(0, remaining - (moves - y) * cap)
        for size in range(min(cap, remaining), smallest - 1, -1):
            for upper, lower in pairs[size]:
                extension = (upper << (p * y)) | (lower << (p * (p - y)))
                witness = complete(y + 1, mask | extension, remaining - size, cap)
                if witness is not None:
                    return witness
        return None

    for row in anchors:
        remaining = target - row.bit_count()
        for size in range(max(pairs), (remaining + moves - 1) // moves - 1, -1):
            for upper, lower in pairs[size]:
                if not canonical_pair(upper, lower, p):
                    continue
                block = row | (upper << p) | (lower << (p * (p - 1)))
                witness = complete(2, block, remaining - size, size)
                if witness is not None:
                    return tested, witness
    return tested, None


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("prime", choices=(3, 5, 7), type=int)
    parser.add_argument("size", type=int)
    args = parser.parse_args()
    if not 2 <= args.size <= args.prime ** 2:
        parser.error("Choose a size between two and the number of grid points.")
    count, witness = search(args.prime, args.size)
    print(f"Checked {count} normalized candidates at size {args.size} in the {args.prime} by {args.prime} grid.")
    if witness is None:
        print("Every candidate contains a nonempty balanced subset.")
    else:
        print("Witness:", [(i % args.prime, i // args.prime) for i in members(witness)])


if __name__ == "__main__":
    main()
