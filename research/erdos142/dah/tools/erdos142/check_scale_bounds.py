"""Exhaustive small checks for the gap packing and cell distribution bounds."""

import argparse


def free_masks(n, k):
    edges = [
        sum(1 << (x + i * d) for i in range(k))
        for d in range(1, (n - 1) // (k - 1) + 1)
        for x in range(n - (k - 1) * d)
    ]
    return [
        mask for mask in range(1 << n)
        if all(mask & edge != edge for edge in edges)
    ]


def check_packings(families, k, limit):
    count = 0
    free = [set(family) for family in families]
    for a in range(1, limit):
        for b in range(1, limit - a + 1):
            for gap in range(limit - a - b + 1):
                stride = gap + 1
                if (a + gap) // stride + (b + gap) // stride >= k:
                    continue
                target = free[a + gap + b]
                for left in families[a]:
                    for right in families[b]:
                        assert left | (right << (a + gap)) in target
                        count += 1
    return count


def check_partitions(families, maxima, limit):
    count = 0
    for n in range(1, limit + 1):
        for m in range(1, n + 1):
            cap = maxima[m]
            for q in range(1, n + 1):
                length = q * m * ((n + q * m - 1) // (q * m))
                # Each consecutive block of q*m sites contains q entire cells.
                cells = [
                    sum(1 << x for x in range(start + r, min(start + q * m, n), q))
                    for start in range(0, length, q * m)
                    for r in range(q)
                ]
                sizes = [cell.bit_count() for cell in cells]
                capacity = len(cells) * cap
                for mask in families[n]:
                    if not mask:
                        continue
                    size = mask.bit_count()
                    occupancy = [(mask & cell).bit_count() for cell in cells]
                    assert max(occupancy) <= cap
                    # The union giving the largest excess includes exactly
                    # the cells with positive empirical-minus-uniform mass.
                    excess = sum(max(0, n * a - size * l) for a, l in zip(occupancy, sizes))
                    rhs = 2 * capacity * length - size * length - capacity * n
                    assert excess * capacity * length <= n * size * rhs
                    count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=12)
    args = parser.parse_args()
    if args.max_n < 2:
        parser.error("--max-n must be at least two")
    for k in range(3, 9):
        families = [free_masks(n, k) for n in range(args.max_n + 1)]
        maxima = [max(mask.bit_count() for mask in family) for family in families]
        for n in range(1, args.max_n // 2 + 1):
            a, b = maxima[n], maxima[2 * n]
            assert 7 * a <= 6 * b
            if k >= 4:
                assert 3 * a <= 2 * b
            if k >= 6:
                assert b * b >= a * b + a * a
        packings = check_packings(families, k, args.max_n)
        partitions = check_partitions(families, maxima, args.max_n) if k <= 4 else 0
        print(f"k={k} packings={packings} cell comparisons={partitions}")


if __name__ == "__main__":
    main()
