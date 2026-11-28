"""Check the integer parabola construction and its disjoint shifted triples."""

import argparse
from itertools import product
from math import isqrt


DIGITS = (0, 1, 3, 4)
LIFTS = {a + c - 2 * b: (a, b, c) for a, b, c in product(DIGITS, repeat=3)}


def encode(p, u, low_lift, high_lift, transposed):
    low, high = (u, u * u % p)
    if transposed:
        low, high = high, low
    tag = 100 * p * p if transposed else 0
    return tag + low + p * low_lift + 10 * p * (high + p * high_lift)


def digit_set(p):
    return {
        encode(p, u, low, high, transposed)
        for transposed in (False, True)
        for u in range(p)
        for low, high in product(DIGITS, repeat=2)
    }


def off_center_matching(p, h):
    """Return disjoint ordered integer triples of defect h."""
    base = 10 * p
    high = (h + base // 2) // base
    low = h - base * high
    if low % p == 0 and high % p == 0:
        # In this range the offset fits in the low lift digits of each row.
        assert high == 0
        lifts = LIFTS[low // p]
        return [tuple(encode(p, u, e, 0, False) for e in lifts) for u in range(p)]

    transposed = low % p == 0
    s, t = (high, low) if transposed else (low, high)
    denominator_inverse = pow(2 * s, -1, p)
    used = set()
    matching = []
    for u in range(p):
        y = (t - u * u - (s - u) ** 2) * denominator_inverse % p
        rows = (y + u) % p, y, (y + s - u) % p
        support = set(rows)
        if len(support) != 3 or not used.isdisjoint(support):
            continue
        first, second = rows, tuple(row * row % p for row in rows)
        if transposed:
            first, second = second, first
        first_difference = first[0] + first[2] - 2 * first[1]
        second_difference = second[0] + second[2] - 2 * second[1]
        assert (low - first_difference) % p == (high - second_difference) % p == 0
        first_lifts = LIFTS[(low - first_difference) // p]
        second_lifts = LIFTS[(high - second_difference) // p]
        matching.append(tuple(encode(p, row, a, b, transposed)
                              for row, a, b in zip(rows, first_lifts, second_lifts)))
        used.update(support)
    return matching


def verify(p):
    points = digit_set(p)
    assert len(points) == 32 * p and min(points) == 0 and max(points) < 150 * p * p
    for y in points:
        assert all(2 * y - x not in points for x in points if x < y)
    minimum = p
    for h in range(1, p * p + 1):
        matching = off_center_matching(p, h)
        assert 18 * len(matching) >= p - 3
        occupied = set()
        for x, y, z in matching:
            support = {x, y, z}
            assert x + z - 2 * y == h and support <= points
            assert support.isdisjoint(occupied)
            occupied.update(support)
        minimum = min(minimum, len(matching))
    return minimum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-prime", type=int, default=31)
    args = parser.parse_args()
    assert set(LIFTS) == set(range(-8, 9))
    for p in range(5, args.max_prime + 1, 2):
        if all(p % q for q in range(3, isqrt(p) + 1, 2)):
            size = verify(p)
            print(f"p={p} points={32*p} offsets={p*p} smallest_certified_matching={size}")


if __name__ == "__main__":
    main()
