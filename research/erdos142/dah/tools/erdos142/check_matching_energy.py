"""Check second-moment counting and integer lifts for independently moved rows."""

import argparse
from collections import Counter
from itertools import product
from random import Random

from parabola_offsets import DIGITS, LIFTS


def energy(points, p):
    differences = Counter((a - b) % p for a, b in product(points, repeat=2))
    return sum(count**2 for count in differences.values())


def make_seed(p, rng):
    order = list(range(p))
    rng.shuffle(order)
    seed = set()
    for v in order:
        if any((v + a - 2 * b) % p == 0 or (a + b - 2 * v) % p == 0
               for a, b in product(seed, repeat=2)):
            continue
        seed.add(v)
    return seed


def check_rows(seed, p, rows, rng):
    scales = {i: rng.randrange(1, p) for i in set(rows)}
    shifts = {i: rng.randrange(p) for i in set(rows)}
    sets = [sorted(scales[i] * v % p for v in seed) for i in rows]
    buckets = [[] for _ in range(p)]
    for x, y, z in product(*sets):
        buckets[(x + z - 2 * y) % p].append((x, y, z))
    s = len(seed)
    largest_energy = max(energy(points, p) for points in sets)
    degree_squares = 0
    matchings = []
    for bucket in buckets:
        degrees = Counter()
        occupied = set()
        disjoint = []
        for triple in bucket:
            support = set(triple)
            degrees.update(support)
            if occupied.isdisjoint(support):
                disjoint.append(triple)
                occupied.update(support)
        degree_squares += sum(v**2 for v in degrees.values())
        matchings.append(disjoint)
    mass = sum(map(len, matchings))
    assert s**6 <= 3 * mass * degree_squares
    assert degree_squares <= 9 * s * largest_energy
    assert 27 * mass * largest_energy >= s**5

    width = 10 * p
    points = {width*i + (scales[i]*v + shifts[i]) % p + p*e
              for i in set(rows) for v in seed for e in DIGITS}
    assert all(2*y - x not in points for x in points for y in points if x < y)
    i, j, k = rows
    translation = shifts[i] + shifts[k] - 2 * shifts[j]
    lifted_count = 0
    for r in range(-5*p, 5*p + 1):
        occupied = set()
        for triple in matchings[(r - translation) % p]:
            a, b, c = ((v + shifts[row]) % p for row, v in zip(rows, triple))
            diff = r - (a + c - 2*b)
            assert diff % p == 0
            e, f, g = LIFTS[diff // p]
            x, y, z = width*i + a+p*e, width*j + b+p*f, width*k + c+p*g
            assert x+z-2*y == width*(i+k-2*j) + r
            support = {x, y, z}
            assert support <= points and occupied.isdisjoint(support)
            occupied.update(support)
            lifted_count += 1
    return lifted_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=142)
    parser.add_argument("--trials", type=int, default=4)
    args = parser.parse_args()
    rng = Random(args.seed)
    checks = lifts = 0
    # All five possible equality patterns; the three distinct row labels are 3-free.
    patterns = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 3)]
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        for _ in range(args.trials):
            seed = make_seed(p, rng)
            for rows in patterns:
                lifts += check_rows(seed, p, rows, rng)
                checks += 1
    print(f"row configurations checked={checks}  disjoint lifted triples checked={lifts}")


if __name__ == "__main__":
    main()
