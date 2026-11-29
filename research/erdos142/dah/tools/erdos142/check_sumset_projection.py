"""Exhaustive finite checks of midpoint projection, cropping and restricted sums."""

from collections import defaultdict
from itertools import combinations, product


def subsets(points):
    return (sub for n in range(1, len(points) + 1) for sub in combinations(points, n))


def contains_progression(values, k, modulus=None):
    values = set(values)
    for x, y in product(values, repeat=2):
        if x == y:
            continue
        terms = (x + i * (y - x) for i in range(2, k))
        if modulus is not None:
            terms = (term % modulus for term in terms)
        if all(term in values for term in terms):
            return True
    return False


def projection_checks(a, p, m):
    ordinary_sums = {x + y for x in a for y in a}
    endpoint_pairs = [(i, j, a[i] + a[j]) for j in range(len(a)) for i in range(j + 1)]
    is_free = [k for k in (3, 4, 5) if not contains_progression(a, k)]
    losses = [0] * len(a)
    maps = 0
    max_kept = 0
    for u in range(1, p):
        slopes = [u * x % p for x in a]
        for v in range(p):
            labels = [((g + v) % p) % m for g in slopes]
            sums = defaultdict(set)
            for i, j, t in endpoint_pairs:
                sums[(labels[i] + labels[j]) % m].add(t)
            kept = []
            for i, z in enumerate(a):
                if sums[(2 * labels[i]) % m] == {2 * z}:
                    kept.append(labels[i])
                    assert labels.count(labels[i]) == 1
                else:
                    losses[i] += 1
            max_kept = max(max_kept, len(kept))
            for k in is_free:
                assert not contains_progression(kept, k, m)
            maps += 1
    for bad in losses:
        assert bad * m <= 2 * (len(ordinary_sums) - 1) * maps
    assert m * max_kept >= len(a) * (m - 2 * (len(ordinary_sums) - 1))
    return maps


def conditional_checks():
    total = 0
    for p in (13, 19, 31):
        for m in range(2, p):
            for b in range(p):
                residues = {h % p for h in range(-2 * b, 2 * (p - 1 - b) + 1)
                            if h % m == 0 and h % p != 0}
                for d in range(1, p):
                    hits = sum(u * d % p in residues for u in range(1, p))
                    assert m * hits <= 2 * (p - 1)
                    total += 1
    return total


def restricted_checks():
    sets = list(subsets(tuple(range(7))))
    maxima = {}
    for c, d in product(sets, repeat=2):
        full = {x+y for x in c for y in d}
        restricted = {x+y for x in c for y in d if x != y}
        unique = {x for x in set(c).intersection(d) if 2*x not in restricted}
        assert full - restricted == {2*x for x in unique}
        assert not contains_progression(unique, 3)
        maxima[len(full)] = max(maxima.get(len(full), 0), len(unique))
    for n in range(1, 14):
        r = max(len(a) for a in subsets(tuple(range(n))) if not contains_progression(a, 3))
        u = max(v for h, v in maxima.items() if h <= n)
        assert r <= 2*u and u <= 8*r
    return len(sets)**2


if __name__ == "__main__":
    maps = 0
    for a in subsets(tuple(range(6))):
        s = len({x+y for x in a for y in a})
        for modulus in sorted({5, 9, 4*s}):
            maps += projection_checks(a, 47, modulus)
    for a, p in [((-9, -7, -3, 2, 7, 10), 83), ((-40, -32, -7, 3, 19), 127)]:
        maps += projection_checks(a, p, 4*len({x+y for x in a for y in a}))
    print(f"{maps:,} affine projections, {conditional_checks():,} conditional counts, "
          f"{restricted_checks():,} pairs of summand sets")
