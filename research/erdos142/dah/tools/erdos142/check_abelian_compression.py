"""Finite checks of the endpoint projection and the mixed-prime counting argument."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import gcd, lcm, prod
from random import Random


@cache
def points(moduli):
    return tuple(product(*(range(m) for m in moduli)))


@cache
def endpoint(moduli, middle, last):
    return tuple((2 * y - z) % m for m, y, z in zip(moduli, middle, last))


def endpoints(moduli, subset):
    return {endpoint(moduli, y, z) for y in subset for z in subset}


def cap(moduli, subset):
    return all(y == z or endpoint(moduli, y, z) not in subset
               for y in subset for z in subset)


def candidate_subsets(moduli, rng, limit):
    universe = points(moduli)
    sample = rng.sample(universe, min(limit, len(universe)))
    for size in range(1, len(sample) + 1):
        for candidate in combinations(sample, size):
            yield frozenset(candidate)


def row_maps(moduli):
    target = lcm(*moduli)
    return [
        {v: (sum(a * x * (target // m) for a, x, m in zip(row, v, moduli))
             % target,) for v in points(moduli)}
        for row in points(moduli)
    ]


def order(moduli, v):
    return lcm(*(m // gcd(m, x) for m, x in zip(moduli, v)))


def project(moduli, subset, candidates, mapping, destination):
    counts = Counter(mapping[t] for t in candidates)
    pins = {x for x in subset if counts[mapping[x]] == 1}
    images = {mapping[x] for x in pins}
    assert len(pins) == len(images)
    assert cap(destination, images)
    assert endpoints(destination, images) <= {mapping[t] for t in candidates}
    for x in pins:
        assert {t for t in candidates if mapping[t] == mapping[x]} == {x}
    return frozenset(images)


def bounded_exponent(moduli, rng, stats):
    rows = row_maps(moduli)
    modulus = lcm(*moduli)
    for v in points(moduli):
        killed = sum(row[v] == (0,) for row in rows)
        assert killed * order(moduli, v) == len(rows)
        stats['kernel orders'] += 1
    for subset in candidate_subsets(moduli, rng, 9):
        if not cap(moduli, subset):
            continue
        candidates = endpoints(moduli, subset)
        # 12 floor(log_2 m) <= 18 log m, so this checks a stronger inequality.
        exponent = 12 * (modulus.bit_length() - 1)
        assert len(subset) ** exponent <= len(candidates) ** (exponent - 1)
        for h in range(2, modulus + 1):
            if modulus % h != 0:
                continue
            buckets = {}
            for element in subset:
                coset = tuple((h * x) % m for m, x in zip(moduli, element))
                buckets.setdefault(coset, set()).add(element)
            for coset, fiber in buckets.items():
                target = {t for t in candidates if
                          tuple((h * x) % m for m, x in zip(moduli, t)) == coset}
                assert endpoints(moduli, fiber) <= target
                exponent = 12 * (h.bit_length() - 1)
                assert len(fiber) ** exponent <= len(target) ** (exponent - 1)
                stats['bounded-exponent fibers'] += 1
        for row in rows:
            project(moduli, subset, candidates, row, (modulus,))
            stats['bounded-exponent maps'] += 1


def power_product(counts):
    return prod(value ** value for value in counts.values())


def sumset_size(moduli, subset):
    return len({tuple((x + y) % m for x, y, m in zip(a, b, moduli))
                for a in subset for b in subset})


def two_primes(first, second, rng, stats):
    moduli = first + second
    split = len(first)
    first_mod = lcm(*first)
    second_mod = lcm(*second)
    middle_moduli = (first_mod,) + second
    end_moduli = (first_mod, second_mod)
    first_maps = [
        {v: row[v[:split]] + v[split:] for v in points(moduli)}
        for row in row_maps(first)
    ]
    second_maps = [
        {v: v[:1] + row[v[1:]] for v in points(middle_moduli)}
        for row in row_maps(second)
    ]
    lifted = {(x % first_mod, x % second_mod): x for x in range(first_mod * second_mod)}
    for subset in candidate_subsets(moduli, rng, 8):
        if not cap(moduli, subset):
            continue
        initial = endpoints(moduli, subset)
        original_sums = sumset_size(moduli, subset)
        suffix_counts = Counter(v[split:] for v in initial)
        suffix_weight = power_product(suffix_counts)
        # The first-coordinate charge is exactly the log of this product.
        assert sum(suffix_counts.values()) == len(initial)
        for first_map in first_maps:
            middle = project(moduli, subset, initial, first_map, middle_moduli)
            current = endpoints(middle_moduli, middle)
            # exp(u H(second component)) = u^u / product n_y^n_y.
            for pool in (current, {first_map[t] for t in initial}):
                observed = Counter(v[0] for v in pool)
                assert power_product(observed) * suffix_weight <= len(initial) ** len(initial)
                stats['mixed-prime counting bounds'] += 1
            for second_map in second_maps:
                final = project(middle_moduli, middle, current, second_map, end_moduli)
                integers = {lifted[v] for v in final}
                assert len(integers) == len(final)
                assert all(y == z or 2 * y - z not in integers
                           for y in integers for z in integers)
                actual_sums = {x + y for x in integers for y in integers}
                assert len(actual_sums) <= 2 * sumset_size(end_moduli, final)
                assert len(actual_sums) <= 2 * original_sums
                stats['two-stage maps and integer lifts'] += 1


def main():
    rng = Random(142)
    stats = Counter()
    for moduli in ((2, 4), (3, 3), (4, 4), (2, 8), (3, 9), (4, 6), (4, 9)):
        bounded_exponent(moduli, rng, stats)
    for first, second in (((2, 2), (3, 3)), ((2, 4), (3, 3))):
        two_primes(first, second, rng, stats)
        two_primes(second, first, rng, stats)
    for key, count in stats.items():
        print(f'{key}: {count:,}')


if __name__ == '__main__':
    main()
