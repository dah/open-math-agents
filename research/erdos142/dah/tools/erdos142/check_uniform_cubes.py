"""Exact small checks for the Gowers cube calculation on random affine rows."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import prod


def cube_vertices(s):
    return list(product((0, 1), repeat=s))


def cube_labels(base, directions, vertices, modulus):
    return tuple((base + sum(h * w for h, w in zip(directions, vertex))) % modulus
                 for vertex in vertices)


def triple_minors():
    count = 0
    for s in range(2, 7):
        for x, y, z in combinations(cube_vertices(s), 3):
            first = [b-a for a, b in zip(x, y)]
            second = [b-a for a, b in zip(x, z)]
            assert any(abs(first[i]*second[j] - first[j]*second[i]) == 1
                       for i, j in combinations(range(s), 2))
            count += 1
    return count


def collision_counts():
    checked = 0
    for q, s in [(3, 4), (5, 4), (6, 3), (9, 3)]:
        vertices = cube_vertices(s)
        values = [cube_labels(0, h, vertices, q)
                  for h in product(range(q), repeat=s)]
        for a, b, c in combinations(range(2**s), 3):
            actual = sum(row[a] == row[b] == row[c] for row in values)
            assert actual == q**(s-2)
            checked += 1
    return checked


def random_row_moments(q, p, outer, inner, s):
    modulus = q*p
    size = len(outer)*len(inner)
    orbit = sorted({tuple(sorted((a*y+b) % p for y in inner))
                    for a in range(1, p) for b in range(p)})
    # Each orbit element has the same number of affine maps taking inner to it.
    number_rows = len(orbit)
    vertices = cube_vertices(s)
    cubes = [cube_labels(x, h, vertices, modulus)
             for x, *h in product(range(modulus), repeat=s+1)]
    power = 2**s

    # First method: evaluate every realization directly on every cube.
    direct = 0
    for rows in product(orbit, repeat=len(outer)):
        lookup = dict(zip(outer, rows))
        membership = [x % p in lookup.get(x % q, ()) for x in range(modulus)]
        counts = Counter(sum(map(membership.__getitem__, cube)) for cube in cubes)
        direct += sum(n * (modulus-size)**i * (-size)**(power-i)
                      for i, n in counts.items())

    # Second method: integrate the factors belonging to each repeated row.
    @cache
    def row_sum(inner_labels):
        return sum(prod(modulus*(y in mask)-size for y in inner_labels)
                   for mask in orbit)

    grouped = Counter()
    for cube in cubes:
        labels = defaultdict(list)
        missing = 0
        for x in cube:
            if x % q in outer:
                labels[x % q].append(x % p)
            else:
                missing += 1
        pattern = tuple(sorted(tuple(sorted(v)) for v in labels.values()))
        grouped[missing, pattern] += 1
    factored = sum(count * (-size)**missing * number_rows**(len(outer)-len(pattern))
                   * prod(row_sum(row) for row in pattern)
                   for (missing, pattern), count in grouped.items())
    assert direct == factored
    return number_rows**len(outer), len(cubes), len(grouped)


if __name__ == "__main__":
    print("unimodular triple projections", triple_minors())
    print("exact row collision counts", collision_counts())
    for dimension in (2, 3):
        print("affine configurations, cubes, patterns", dimension,
              random_row_moments(3, 5, (0, 1), (0, 1), dimension))
