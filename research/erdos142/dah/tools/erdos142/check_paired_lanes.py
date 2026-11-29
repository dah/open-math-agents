"""Deterministic arithmetic checks for the two-copy obstruction."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt


def odd_primes(limit):
    return [p for p in range(3, limit + 1, 2)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def nonsquare(p):
    if p % 4 == 3:
        return -1
    squares = {a * a % p for a in range(p)}
    return next(a for a in range(2, p) if a not in squares)


def norm(x, y, p, d):
    return (x * x - d * y * y) % p


def verify_spheres(p, d):
    shells = defaultdict(set)
    for x, y in product(range(p), repeat=2):
        shells[norm(x, y, p, d)].add((x, y))
    assert shells[0] == {(0, 0)}
    rotations = shells[1]
    expected_energy = 3 * p * (p + 1)
    for radius in range(1, p):
        shell = shells[radius]
        assert len(shell) == p + 1
        a, b = min(shell)
        orbit = {((a * x + d * b * y) % p, (a * y + b * x) % p)
                 for x, y in rotations}
        assert orbit == shell
        differences = Counter(((x - z) % p, (y - w) % p)
                              for x, y in shell for z, w in shell)
        assert differences.pop((0, 0)) == p + 1
        assert max(differences.values()) <= 2
        energy = (p + 1) ** 2 + sum(t * t for t in differences.values())
        assert energy == expected_energy
    return shells


def verify_lifts(p, d, shells):
    base = 4 * p
    rows = {(x, y): base * base * x + base * y + norm(x, y, p, d)
            for x, y in product(range(p), repeat=2)}
    row_values = set(rows.values())
    assert len(row_values) == p * p
    for a, b in combinations(row_values, 2):
        assert 2 * b - a not in row_values and 2 * a - b not in row_values
    checked = 0
    for h in range(1, p, 2):
        for sign in (1, -1):
            radius = (sign * h * pow(2, -1, p)) % p
            witnesses = set()
            for (y1, y2), center in rows.items():
                wy = norm(y1, y2, p, d)
                for v1, v2 in shells[radius]:
                    x1, x2 = (y1 + v1) % p, (y2 + v2) % p
                    z1, z2 = (y1 - v1) % p, (y2 - v2) % p
                    x, z = rows[x1, x2], rows[z1, z2]
                    reflected = (2 * y1 - x1, 2 * y2 - x2,
                                 2 * wy - norm(x1, x2, p, d) + sign * h)
                    inside = all(0 <= t < p for t in reflected)
                    assert inside == (x + z - 2 * center == sign * h)
                    if inside:
                        assert x != z
                        endpoint_digit, center_digit = (0, h) if sign == 1 else (h, 0)
                        endpoints = 2 * x + endpoint_digit, 2 * z + endpoint_digit
                        assert sum(endpoints) == 2 * (2 * center + center_digit)
                        witnesses.add((center, x))
            # Enumerate directly in the integers, without the graph coordinates.
            direct = {(center, x) for center in row_values for x in row_values
                      if 2 * center + sign * h - x in row_values}
            assert witnesses == direct
            checked += len(witnesses)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sphere-limit", type=int, default=67)
    parser.add_argument("--lift-limit", type=int, default=23)
    args = parser.parse_args()
    total_shells = total_lifts = 0
    for p in odd_primes(max(args.sphere_limit, args.lift_limit)):
        d = nonsquare(p)
        shells = verify_spheres(p, d)
        total_shells += p - 1
        if p <= args.lift_limit:
            count = verify_lifts(p, d, shells)
            total_lifts += count
            print(f"p={p}: {p*p} rows, {count} oriented integer triples")
    print(f"{total_shells} nonzero spheres; {total_lifts} oriented integer triples")


if __name__ == "__main__":
    main()
