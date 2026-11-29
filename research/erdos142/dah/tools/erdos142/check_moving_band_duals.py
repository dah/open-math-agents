"""Certify the area bound for two consecutive torus bands with movable endpoints."""

from fractions import Fraction
import json
import lzma
from pathlib import Path


def dual_bound(mesh, single, double, weights, unit):
    size = single + double
    assert 0 <= single <= size <= mesh
    covered = [0] * size
    cost = 0
    for i, j, w in weights:
        assert type(w) is int and w >= 0
        assert 0 <= i <= j < size and (mesh + i + j) % 2 == 0
        mid = (mesh + i + j) // 2
        assert mid < size
        covered[i] += w * (2 if i < single else 1)
        covered[j] += w * (2 if j < single else 1)
        covered[mid] += w * (4 if mid < single else 2)
        cost += w * (2 if j < single else 1)
    fill = sum(max(0, unit - c) for c in covered)
    return Fraction(2 * cost + fill, 2 * unit * mesh)


def certify(mesh, records, unit, coarse=None):
    saved = {(s, h): dual_bound(mesh, s, h, weights, unit) for s, h, weights in records}
    values = {}
    one_cell = Fraction(1, 2 * mesh)
    for size in range(mesh + 1):
        for s in range(size + 1):
            h = size - s
            choices = [size * one_cell]
            if s:
                choices.append(values[s - 1, h] + one_cell)
            if h:
                choices.append(values[s, h - 1] + one_cell)
            if coarse is not None:
                bounds = []
                for r in range(5):
                    low = (s + 4 - r) // 5
                    total = (size + 4 - r) // 5
                    bounds.append(coarse[low, total - low])
                choices.append(sum(bounds) / 5)
            if (s, h) in saved:
                choices.append(saved[s, h])
            values[s, h] = min(choices)
    return values


if __name__ == "__main__":
    path = Path(__file__).with_name("moving-band-duals.json.xz")
    with lzma.open(path, "rt") as source:
        certificates = json.load(source)
    coarse = certify(48, certificates["48"], 10**8)
    fine = certify(240, certificates["240"], 10**12, coarse)
    peak = max(fine.values())
    assert peak == Fraction(11835051546413, 40000000000000)
    difference = Fraction(1, 2) - peak + Fraction(44, 10**8)
    assert difference > 0 and 24 * difference**2 > 1
    print(f"All {len(fine)} pairs of band sizes satisfy area ≤ {peak} = {float(peak):.13f}.")
    print("Gap above the constructed area is less than 0.00000044.")
