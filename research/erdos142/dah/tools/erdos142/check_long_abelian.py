"""Verify long progression reflection in primary groups and mixed examples."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import lcm
from random import Random

from check_abelian_compression import candidate_subsets, endpoints, points, row_maps


LENGTHS = (3, 4, 5, 8, 12)


@cache
def terms(moduli, first, second, k):
    return tuple(tuple((a + j * (b - a)) % m for a, b, m in zip(first, second, moduli))
                 for j in range(k))


def progressions(moduli, subset, k):
    result = set()
    for a, b in product(subset, repeat=2):
        if a != b:
            sequence = terms(moduli, a, b, k)
            if all(x in subset for x in sequence):
                result.add(sequence)
    return result


def run_group(moduli, rng, stats):
    rows, modulus = row_maps(moduli), lcm(*moduli)
    for subset in candidate_subsets(moduli, rng, 7):
        candidates = endpoints(moduli, subset)
        for row in rows:
            multiplicity = Counter(row[t] for t in candidates)
            pins = frozenset(x for x in subset if multiplicity[row[x]] == 1)
            images = {row[x] for x in pins}
            assert len(images) == len(pins)
            for k in LENGTHS:
                source = progressions(moduli, pins, k)
                projected = {tuple(row[x] for x in sequence) for sequence in source}
                actual = progressions((modulus,), images, k)
                assert projected == actual
                stats['set-map-length comparisons'] += 1
                stats['reflected nonconstant progressions'] += len(actual)


def main():
    stats, rng = Counter(), Random(142)
    for p in (2, 3):
        moduli = (p, p)
        grid = points(moduli)
        for n in range(len(grid) + 1):
            for choices in combinations(grid, n):
                subset = frozenset(choices)
                three = progressions(moduli, subset, 3)
                for k in LENGTHS[1:]:
                    assert {seq[:3] for seq in progressions(moduli, subset, k)} == three
                    stats['short-cycle comparisons'] += 1
    for moduli in ((4, 4), (2, 8), (3, 9), (4, 6), (5, 7)):
        run_group(moduli, rng, stats)
    first, second = (5, 5), (7, 7)
    rows = row_maps(first), row_maps(second)
    for a, b in product(points(first), points(second)):
        if not any(a + b):
            continue
        zeros = [sum(row[x] == (0,) for row in family) for family, x in zip(rows, (a, b))]
        killed = zeros[0] * zeros[1]
        expected_order = (5 if any(a) else 1) * (7 if any(b) else 1)
        assert killed * expected_order == len(rows[0]) * len(rows[1])
        stats['mixed-prime defect counts'] += 1
    for key, count in stats.items():
        print(f'{key}: {count:,}')


if __name__ == '__main__':
    main()
