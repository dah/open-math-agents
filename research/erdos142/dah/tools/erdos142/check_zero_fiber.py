"""Check the finite witness that completes the uniform interval exponent 599/400."""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path


def ordinary(points):
    support = set(points)
    assert len(support) == len(points) and min(points) >= 0
    assert all(2 * y - x not in support for x, y in combinations(sorted(points), 2))


def modular(points, modulus):
    support = set(points)
    assert len(support) == len(points) and all(0 <= x < modulus for x in points)
    assert all((2 * y - x) % modulus not in support for x in points for y in points if x != y)


def coordinates(data):
    top, first, middle = data["top_rows"], data["first_digits"], data["middle_digits"]
    regular = sorted(397 * (275 * q + a) + b for q in top for a in first for b in middle)
    high = [h for h in regular if h < data["high_limit"]]
    groups = data["zero_groups"]
    extra = sorted(397 * t + r for group in groups for r in group["residues"] for t in group["rows"])
    return high, data["outer_digits"], extra


def verify(data):
    ordinary(data["top_rows"])
    modular(data["first_digits"], 275)
    modular(data["middle_digits"], 397)
    groups = data["zero_groups"]
    modular([r for group in groups for r in group["residues"]], 397)
    for group in groups:
        ordinary(group["rows"])

    high, digits, extra = coordinates(data)
    modular(digits, 275)
    assert 0 not in digits and all((2 * x) % 275 not in digits for x in digits)
    rows = set(high)
    assert len(rows) == len(high) and len(set(extra)) == len(extra)
    assert all(2 * z - 1 - x not in rows for z in extra for x in high)
    width = 1 + max(275 * max(high) + max(digits), 275 * max(extra))
    count = len(high) * len(digits) + len(extra)
    assert count >= 556122 and width**400 <= 555337**599
    return len(high), len(digits), len(extra), count, width


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the three expanded lists for the Rust verifier")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_name("zero-fiber-certificate.json").read_text())
    if args.emit:
        for values in coordinates(data):
            print(*values)
    else:
        h, d, z, count, width = verify(data)
        print(f"{h} rows × {d} digits + {z} zero-residue points = {count} points.")
        print(f"Largest positive coordinate: {width}.")
        print("Exponent 599/400 verified throughout [555337, 556122].")
