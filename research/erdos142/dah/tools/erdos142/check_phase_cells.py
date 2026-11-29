"""Finite checks for coarse cells, polynomial changes of variables and localization."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def edges_of_cells(q, k):
    patterns = set()
    for errors in product(*(range(j + 1) for j in range(k))):
        for b in range(q):
            support = tuple(sorted({(j * b + e) % q for j, e in enumerate(errors)}))
            if len(support) >= 2:
                patterns.add(support)
    return {frozenset((a + z) % q for z in pattern)
            for a in range(q) for pattern in patterns}


def greedy_independent(vertices, edges, rng):
    by_vertex = {v: [] for v in vertices}
    for edge in edges:
        for v in edge:
            by_vertex[v].append(edge - {v})
    order = sorted(vertices)
    rng.shuffle(order)
    chosen = set()
    for v in order:
        if not any(other <= chosen for other in by_vertex[v]):
            chosen.add(v)
    return chosen


def small_cycle(q, p, k, rng):
    edges = edges_of_cells(q, k)
    small_degrees = Counter(v for edge in edges if len(edge) < k for v in edge)
    assert len({small_degrees[v] for v in range(q)}) == 1
    pair_degrees = Counter(pair for edge in edges if len(edge) == k
                           for pair in combinations(sorted(edge), 2))
    chosen = greedy_independent(range(q), edges, rng)
    n = (p + 1) // 2
    inner_edges = {frozenset(x + i * h for i in range(k))
                   for x in range(n) for h in range(1, (n - 1 - x) // (k - 1) + 1)}
    inner = greedy_independent(range(n), inner_edges, rng)
    copies = {}
    for row in sorted(chosen):
        a, b = rng.randrange(1, p), rng.randrange(p)
        copies[row] = {(a * x + b) % p for x in inner}
    result = {x for x in range(p) if x in copies.get(q*x // p, ())}
    nonconstant_cells = 0
    for x in range(p):
        for h in range(1, p):
            points = {(x + i*h) % p for i in range(k)}
            cells = frozenset(q*y // p for y in points)
            if len(cells) > 1:
                assert cells in edges and not cells <= chosen
                nonconstant_cells += 1
            assert not points <= result
    return (len(edges), max(pair_degrees.values()), small_degrees[0],
            p*(p-1), nonconstant_cells, len(result))


def polynomial(coeffs, x, p):
    value = 0
    for c in reversed(coeffs):
        value = (value*x + c) % p
    return value


def change_of_variables(p, max_degree):
    values = range(p)
    checks = 0
    for nonconstant in product(values, repeat=max_degree):
        coeffs = (0, *nonconstant)
        for a, b in ((2, 1), (3, 4), (p-1, 2)):
            composed = [sum(coeffs[j] * comb(j, i) * a**i * b**(j-i)
                            for j in range(i, max_degree + 1)) % p
                        for i in range(max_degree + 1)]
            for x in values:
                assert polynomial(composed, x, p) == polynomial(coeffs, (a*x+b) % p, p)
                checks += 1
            if any(coeffs):
                degree = max(i for i, c in enumerate(coeffs) if c)
                assert composed[degree] == coeffs[degree] * pow(a, degree, p) % p
    return checks


def localized_phases(p):
    # Work with histograms of powers of a primitive pth root. Equal amounts in
    # every bin have zero character sum. This checks Fourier completion exactly.
    checks = 0
    masks = [{0, 1, 4}, {1, 2, p-1}, {0, 3, 5, 6}]
    intervals = [range(1, 5), range(3, 8), range(p-2, p)]
    for coefficients in product(range(p), repeat=3):
        points = [polynomial((0, *coefficients), x, p) for x in range(p)]
        for mask, interval in zip(masks, intervals):
            left = Counter(points[x] for x in mask if x in interval)
            right = Counter((points[x] + freq * (x-y)) % p
                            for freq in range(p) for y in interval for x in mask)
            residues = [right[v] - p*left[v] for v in range(p)]
            assert len(set(residues)) == 1
            checks += 1
    return checks


if __name__ == "__main__":
    rng = Random(142)
    total = 0
    for k, q, p in [(3, 11, 31), (3, 31, 211), (4, 13, 37),
                    (4, 23, 137), (5, 17, 43), (5, 23, 173)]:
        data = small_cycle(q, p, k, rng)
        print(f"k={k}, q={q}, p={p}", *data)
        total += data[3]
    print("cyclic progressions checked", total)
    print("polynomial substitutions checked", change_of_variables(13, 3))
    print("exact localized character sums checked", localized_phases(11))
