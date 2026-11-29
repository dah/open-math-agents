"""Exact tests of the linear projection and the coupled entropy estimates."""

from collections import Counter
from itertools import product
from math import prod


def projections(prime, target_dimension, source):
    plane = list(product(range(prime), repeat=2))
    index = {v: i for i, v in enumerate(plane)}
    sums = [[index[tuple((x + y) % prime for x, y in zip(a, b))] for b in plane] for a in plane]
    matrices = list(product(plane, repeat=target_dimension))
    labels = [
        [tuple(sum(x * y for x, y in zip(row, point)) % prime for row in matrix) for point in plane]
        for matrix in matrices
    ]
    q = prime**target_dimension
    cases = 0
    for mask in range(1, 1 << len(source)):
        chosen = [index[x] for i, x in enumerate(source) if mask >> i & 1]
        counts = Counter(sums[x][y] for x in chosen for y in chosen)
        collisions = Counter()
        for projection in labels:
            sum_fibers = Counter(projection[s] for s in counts)
            good = []
            for z in chosen:
                false_sums = sum_fibers[projection[sums[z][z]]] - 1
                collisions[z] += false_sums
                if not false_sums:
                    good.append(z)
            assert len({projection[z] for z in good}) == len(good)
            projected_counts = Counter(projection[sums[x][y]] for x in good for y in good)
            assert all(projected_counts[projection[sums[z][z]]] <= counts[sums[z][z]] for z in good)
            cases += 1
        assert all(q * collisions[z] == (len(counts) - 1) * len(matrices) for z in chosen)
    return cases


def mass_product(counts):
    return prod(x**x for x in counts if x)


def compositions(n):
    for a in range(n + 1):
        for b in range(n + 1 - a):
            yield a, b, n - a - b


def entropy_cases():
    checked = 0
    for n in range(1, 9):
        for masses in compositions(n):
            sum_counts = [sum(masses[i] * masses[(j - i) % 3] for i in range(3)) for j in range(3)]
            diff_counts = [sum(masses[i] * masses[(i - j) % 3] for i in range(3)) for j in range(3)]
            plus, minus, original = map(mass_product, (sum_counts, diff_counts, masses))
            assert plus**2 <= n**(n*n) * minus * original**n
            for row0, row1 in product(compositions(masses[0]), compositions(masses[1])):
                row2 = tuple(masses[j] - row0[j] - row1[j] for j in range(3))
                if min(row2) < 0:
                    continue
                joint = (row0, row1, row2)
                output = [sum(joint[i][(j - i) % 3] for i in range(3)) for j in range(3)]
                assert plus * minus <= n**(2*n*n) * (original * mass_product(output))**n
                checked += 1
    return checked


if __name__ == "__main__":
    plane3 = list(product(range(3), repeat=2))
    sample5 = [(0, 0), (1, 0), (0, 1), (1, 1), (3, 2), (1, 4), (4, 2), (2, 3)]
    tests = projections(3, 1, plane3) + projections(3, 2, plane3) + projections(5, 1, sample5)
    print(f"{tests} set-map pairs, {entropy_cases()} exact entropy comparisons for couplings")
