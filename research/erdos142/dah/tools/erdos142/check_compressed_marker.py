"""Certify a missing part of the sumset of the ten-dimensional torus block."""

from decimal import localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import ceil, floor

from check_linear_gap_profiles import area2
from check_nested_marker import box_integral
from check_projected_marker import (
    COST, CUTOFF, H, KNEE, Q, SHEETS, V, bands, polygon, remove, sheets, slice_width, volume,
)
from check_wide_product import Line, Segment, decimal, integrate_jumps, scale


def hull(points):
    points = sorted(set(points))

    def chain(ordered):
        result = []
        for x, y in ordered:
            while len(result) >= 2:
                a, b = result[-2]
                c, d = result[-1]
                if (c - a) * (y - b) > (d - b) * (x - a):
                    break
                result.pop()
            result.append((x, y))
        return result[:-1]

    return chain(points) + chain(reversed(points))


def halfplanes(poly):
    # A counterclockwise boundary puts the interior to the left of each edge.
    return [(b - y, x - a, a * y - b * x)
            for (x, y), (a, b) in zip(poly, poly[1:] + poly[:1])]


def sup_interval(poly, normal):
    a, b = normal
    values = [x * a + y * b for x, y in poly]
    return min(values), max(values)


def separated(gap, left, right, shift):
    # A supporting line for two disjoint polygon interiors has a normal from
    # the gap or an edge of one original summand. Evaluate on the summands
    # separately, independently of how their pairwise sums were hulled.
    axes = {(a, b) for shape in (gap, left, right) for a, b, _ in halfplanes(shape) if a or b}
    for axis in axes:
        offset = sum(x * y for x, y in zip(axis, shift))
        g0, g1 = sup_interval(gap, axis)
        l0, l1 = sup_interval(left, axis)
        r0, r1 = sup_interval(right, axis)
        if g1 <= l0 + r0 + offset or l1 + r1 + offset <= g0:
            return True
    return False


def physical(h, q):
    return 2 * KNEE - h, F(1, 4) + V * (h / 2 - q)


def inverse(r, a):
    h = 2 * KNEE - r
    return h, h / 2 - (a - F(1, 4)) / V


def first_projections(cells):
    ordinary = [polygon([row[2:] for row in part]) for part in bands(H, Q)]
    added = []
    for (tau, sigma), pieces in zip(SHEETS, cells):
        for piece in pieces:
            added.append([(KNEE - h / 2 + F(tau, 2),
                           F(1, 8) + V * (h / 2 - q) / 2 + F(sigma, 2)) for h, q in piece])
    return ordinary, added


def first_gap(cells):
    ordinary, added = first_projections(cells)
    # 0 <= h <= 1, 0 <= q <= h, and |V(h/2-q)| <= 1/2.
    region = polygon([(-1, 1, 0), (V / 2, -V, -F(1, 2)), (-V / 2, V, -F(1, 2))])
    gaps = [region]
    targets = [physical(*vertex) for vertex in region]
    supports = []
    for left, right in [*product(ordinary, added), *combinations_with_replacement(added, 2)]:
        shifts = []
        for index in (0, 1):
            low = min(v[index] for v in targets) - max(v[index] for v in left) - max(v[index] for v in right)
            high = max(v[index] for v in targets) - min(v[index] for v in left) - min(v[index] for v in right)
            shifts.append(range(ceil(low), floor(high) + 1))
        for dr, da in product(*shifts):
            support = hull(inverse(r + u + dr, a + b + da) for r, a in left for u, b in right)
            gaps = remove(gaps, halfplanes(support))
            supports.append((left, right, (dr, da)))
    for piece in gaps:
        gap = [physical(*vertex) for vertex in piece]
        assert all(separated(gap, left, right, shift) for left, right, shift in supports)
    area = sum(map(area2, gaps)) * V / 2
    print(f"{len(gaps)} gap cells, {len(supports)} translated supports, first gap area {area}")
    return gaps


def main():
    cells = sheets()
    block = volume(cells)
    gaps = first_gap(cells)
    first = scale(slice_width(gaps), COST)
    other = [Segment(F(0), 1 / V, Line(V, F(0))), Segment(1 / V, F(1), Line(F(0), F(1)))]
    missing = integrate_jumps([first] + [other] * 4, CUTOFF)
    assert missing == box_integral(first, other, 5, CUTOFF)
    print("missing volume", missing)
    assert F("0.0000665485554545") < missing < F("0.0000665485554547")
    assert F("0.30230641268165")**5 < block / (1 - missing) < F("0.30230641268167")**5
    with localcontext() as ctx:
        ctx.prec = 60
        ratio = decimal(block / (1 - missing))
        coefficient = 2 * (-ratio.ln() / 5).sqrt()
        assert decimal(F("2.18752295023295")) < coefficient < decimal(F("2.18752295023298"))
        print(f"missing {decimal(missing):.16f}, normalized ratio {(ratio.ln()/5).exp():.16f}")
        print(f"exponent coefficient {coefficient:.16f}")


if __name__ == "__main__":
    main()
