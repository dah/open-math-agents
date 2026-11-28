"""Certify circle lifts by eliminating the two real variables start and step."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction


def chart_interval(chart, half_period, gap_radii):
    left = chart * half_period + gap_radii[chart % 2]
    right = (chart + 1) * half_period - gap_radii[(chart + 1) % 2]
    return left, right


def verify(half_period, even_gap, odd_gap, length):
    if not 0 < even_gap + odd_gap < half_period or min(even_gap, odd_gap) < 0:
        raise ValueError("The two open intervals must have positive length.")
    if length < 3:
        raise ValueError("At least three terms are required.")
    radii = even_gap, odd_gap
    counts = Counter()
    witnesses = {}

    def extend(word, bands, low, high):
        j = len(word)
        ordinary = all(c - b == b - a for a, b, c in zip(word, word[1:], word[2:]))
        counts[j, ordinary] += 1
        if not ordinary and j not in witnesses:
            step = (low + high) / 2
            start_low = max(left - i * step for i, (left, _) in enumerate(bands))
            start_high = min(right - i * step for i, (_, right) in enumerate(bands))
            witnesses[j] = (start_low + start_high) / 2, step, word
        if j == length:
            return
        for next_chart in (word[-1], word[-1] + 1):
            left, right = chart_interval(next_chart, half_period, radii)
            next_low, next_high = low, high
            for i, (old_left, old_right) in enumerate(bands):
                next_low = max(next_low, Fraction(left - old_right, j - i))
                next_high = min(next_high, Fraction(right - old_left, j - i))
            if next_low < next_high:
                extend(word + (next_chart,), bands + [(left, right)], next_low, next_high)

    for first in (0, 1):
        band = chart_interval(first, half_period, radii)
        extend((first,), [band], Fraction(0), Fraction(half_period))
    return counts, witnesses


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, nargs=4, metavar=("HALF", "EVEN_GAP", "ODD_GAP", "K"))
    args = parser.parse_args()
    cases = [args.case] if args.case else [(7, 2, 1, 5), (28, 7, 3, 7), (12, 3, 1, 9)]
    for half, even, odd, k in cases:
        counts, witnesses = verify(half, even, odd, k)
        density = Fraction(half - even - odd, half)
        print(f"Period {2*half}, gap radii {even}, {odd}, density {density}")
        print("Lengths and feasible ordinary/mixed chart words:")
        for j in range(3, k + 1):
            print(f"  {j}: {counts[j, True]} / {counts[j, False]}")
        if witnesses:
            j = max(witnesses)
            start, step, word = witnesses[j]
            print(f"  Mixed witness at length {j}: start {start}, step {step}, charts {word}")
        if not args.case:
            assert counts[k, True] == 4 and counts[k, False] == 0
            assert counts[k-1, False] > 0


if __name__ == "__main__":
    main()
