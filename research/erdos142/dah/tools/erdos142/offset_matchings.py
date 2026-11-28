"""Exact disjoint offset-midpoint matchings in maximum three-term-free sets."""

import argparse
from functools import cache
from math import isqrt


def subsets_of_size(n, size, previous):
    """Enumerate in increasing order, excluding each completed progression."""
    def walk(chosen, available, need):
        if need == 0:
            yield chosen
            return
        while available.bit_count() >= need:
            first = available & -available
            v = first.bit_length() - 1
            span = available.bit_length() - v
            if span < len(previous) and previous[span] < need:
                return
            available ^= first
            after = available
            prior = chosen
            while prior:
                bit = prior & -prior
                a = bit.bit_length() - 1
                after &= ~(1 << (2 * v - a))
                prior ^= bit
            yield from walk(chosen | first, after, need - 1)

    yield from walk(0, (1 << n) - 1, size)


def matching_size(points, shift):
    """Maximum number of disjoint supports, allowing a repeated midpoint row."""
    index = {x: i for i, x in enumerate(points)}
    edges = set()
    for i, x in enumerate(points):
        for j, z in enumerate(points[i + 1:], i + 1):
            for signed_shift in (shift, -shift):
                double_y = x + z - signed_shift
                if double_y % 2 == 0 and double_y // 2 in index:
                    edges.add((1 << i) | (1 << j) | (1 << index[double_y // 2]))
    incident = [[e for e in edges if (e >> i) & 1] for i in range(len(points))]

    @cache
    def maximum(remaining):
        if remaining == 0:
            return 0
        bit = remaining & -remaining
        best = maximum(remaining ^ bit)
        for edge in incident[bit.bit_length() - 1]:
            if remaining & edge == edge:
                best = max(best, 1 + maximum(remaining ^ edge))
        return best

    return maximum((1 << len(points)) - 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=32)
    args = parser.parse_args()
    if args.max_n < 1:
        parser.error("--max-n must be positive")
    previous = [0]
    print("N size maximizers min_over_A max_over_A", flush=True)
    for n in range(1, args.max_n + 1):
        size = previous[-1] + 1
        maxima = list(subsets_of_size(n, size, previous))
        if not maxima:
            size -= 1
            maxima = list(subsets_of_size(n, size, previous))
        assert maxima
        previous.append(size)
        scores = []
        for mask in maxima:
            points = tuple(i for i in range(n) if (mask >> i) & 1)
            # Reflection preserves all unsigned offsets and disjoint supports.
            reflected = tuple(n - 1 - i for i in reversed(points))
            if points <= reflected:
                scores.append(min(matching_size(points, h)
                                  for h in range(1, isqrt(n) + 1, 2)))
        print(n, size, len(maxima), min(scores), max(scores), flush=True)


if __name__ == "__main__":
    main()
