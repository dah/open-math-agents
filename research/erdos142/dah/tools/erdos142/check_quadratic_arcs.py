"""Certify real quadratic circle lifts using exact four-node interpolation tests."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm, prod


def circuit(nodes):
    denominators = [prod(i - j for j in nodes if j != i) for i in nodes]
    multiple = lcm(*map(abs, denominators))
    return tuple(multiple // d for d in denominators)


def feasible_offsets(length, largest_radius):
    """Normalize the first three integer offsets to zero by subtracting a quadratic."""
    offsets = [(0, 0, 0)]
    grouped = []
    for j in range(3, length):
        rows = []
        for triple in combinations(range(j), 3):
            nodes = (*triple, j)
            weights = circuit(nodes)
            rows.append((nodes, weights, sum(map(abs, weights))))
        grouped.extend(rows)
        extended = []
        for word in offsets:
            # This consecutive third difference is an integer of absolute value
            # less than 8 * largest_radius, which is below 2 in every case.
            predicted = word[-3] - 3 * word[-2] + 3 * word[-1]
            for last in range(predicted - 1, predicted + 2):
                candidate = word + (last,)
                if all(largest_radius.denominator *
                       abs(sum(a * candidate[i] for i, a in zip(idx, row))) <
                       largest_radius.numerator * total for idx, row, total in rows):
                    extended.append(candidate)
        offsets = extended
    return offsets, grouped


def check(length, multiplier, wide):
    narrow = Fraction(1, 8)
    denominator = lcm(wide.denominator, narrow.denominator)
    small = int(denominator * narrow)
    increment = int(denominator * (wide - narrow))
    words, rows = feasible_offsets(length, wide)
    assert (0,) * length in words
    tests = 0
    for word in words:
        if not any(word):
            continue
        # Keep only the facets whose narrow radii do not already allow the word.
        active = []
        for nodes, weights, total in rows:
            residual = abs(sum(a * word[i] for i, a in zip(nodes, weights)))
            gap = denominator * residual - small * total
            if gap >= 0:
                active.append((nodes, tuple(map(abs, weights)), gap))
        for x, y, z in product(range(multiplier), repeat=3):
            centers = tuple((x + (y-x)*j + (z-2*y+x)*comb(j, 2) - word[j])
                            % multiplier for j in range(length))
            excluded = any(increment * sum(a for i, a in zip(idx, weights)
                                           if centers[i] == 0) <= gap
                           for idx, weights, gap in active)
            if not excluded:
                raise AssertionError((length, multiplier, wide, centers, word))
            tests += 1
    measure = 2 * (wide + (multiplier - 1) * narrow) / multiplier
    print(f"k={length}, b={multiplier}, wide radius={wide}, measure={measure}, "
          f"{len(words)-1} nonzero offsets, {tests} chart words excluded")


if __name__ == "__main__":
    check(8, 12, Fraction(7, 40))
    check(9, 12, Fraction(5, 24))
    check(12, 8, Fraction(5, 24))
    check(14, 4, Fraction(5, 24))
