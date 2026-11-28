"""Verify an exact dual area bound for variable widths on the two torus bands."""

from fractions import Fraction
import json
from pathlib import Path


def upper_bound(pairs):
    mesh = 240
    split, stop = 120, 200
    unit = 10**12
    coverage = [0] * stop
    cost = 0
    for i, j, weight in pairs:
        assert isinstance(weight, int) and weight >= 0
        assert 0 <= i < split and i <= j < stop
        twice_mid = i + j + mesh
        assert twice_mid % 2 == 0
        mid = twice_mid // 2
        assert split <= mid < stop
        mixed = j >= split
        coverage[i] += 2 * weight
        coverage[j] += (1 if mixed else 2) * weight
        coverage[mid] += 2 * weight
        cost += (1 if mixed else 2) * weight
    # The remaining coefficient of each width uses its cap of one half.
    remaining = sum(max(0, unit - w) for w in coverage)
    return Fraction(2 * cost + remaining, 2 * mesh * unit)


if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("band-profile-dual.json").read_text())
    bound = upper_bound(rows)
    assert bound == Fraction(4734020618563, 16000000000000)
    # bound - (1/2 - 1/sqrt(24)) < 0.00000044, after squaring positive rationals.
    threshold = Fraction(1, 2) - bound + Fraction(44, 10**8)
    assert threshold > 0 and 24 * threshold**2 > 1
    print(f"Area is at most {bound} = {float(bound):.13f}.")
    print(f"Verified {len(rows)} midpoint inequalities on 200 cells. Gap under 0.00000044.")
