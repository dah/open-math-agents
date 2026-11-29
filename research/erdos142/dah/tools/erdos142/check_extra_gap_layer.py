"""Exact projections and volume for a further ten-dimensional midpoint layer."""

from decimal import localcontext
from fractions import Fraction as F
from itertools import product
from math import ceil, floor

from check_compressed_marker import first_gap, first_projections, halfplanes, hull, inverse, physical
from check_linear_gap_profiles import area2, clip
from check_nested_marker import ETA, box_integral, inner_profile
from check_projected_marker import (
    COST, CUTOFF, SHEETS, eliminate, normalize, polygon, remove, sheets, slice_width, volume,
)
from check_wide_product import decimal, integrate_jumps, scale


PLANES = [(0, -1, 0), (-1, 0, -F(17, 100))]


def value(plane, point):
    a, b, c = plane
    return a * point[0] + b * point[1] + c


def plane_domains(gaps):
    result = []
    for a, b, c in PLANES:
        pieces = []
        for gap in gaps:
            poly = gap
            for u, v, w in PLANES:
                poly = clip(poly, (u - a, v - b, w - c))
            if area2(poly):
                pieces.append(hull(poly))
        result.append(pieces)
    return result


def shadow(mid, old, sheet, shift, middle_plane, endpoint_plane):
    def evaluate(y, x):
        z = tuple(2 * (a - b + j) - t for a, b, j, t in zip(y, x, shift, sheet))
        return z, value(endpoint_plane, z) - value(middle_plane, y) - ETA

    vertices = [[evaluate(y, x) for x in old] for y in mid]
    projected = [z for row in vertices for z, v in row if v <= 0]
    for row in [*vertices, *zip(*vertices)]:
        for (z, v), (z1, v1) in zip(row, row[1:] + row[:1]):
            if v * v1 < 0:
                projected.append(tuple(a + v * (b - a) / (v - v1) for a, b in zip(z, z1)))
    return hull(projected)


def elimination_shadow(mid, old, sheet, shift, middle_plane, endpoint_plane):
    # Variables are the two components of w_y followed by the two of w_z.
    rows = [(a, b, 0, 0, c) for a, b, c in halfplanes(hull(mid))]
    for a, b, c in halfplanes(hull(old)):
        # The candidate old point is w_y - (w_z+sheet)/2 + shift.
        off = c + a * (shift[0] - F(sheet[0], 2)) + b * (shift[1] - F(sheet[1], 2))
        rows.append((a, b, -a / 2, -b / 2, off))
    ay, by, cy = middle_plane
    az, bz, cz = endpoint_plane
    rows.append((-ay, -by, az, bz, cz - cy - ETA))
    return eliminate(eliminate(normalize(rows)))


def translations(bounds, mid, old, sheet):
    ranges = []
    for i, bit in enumerate(sheet):
        lo = bounds[i][0] - 2 * (max(v[i] for v in mid) - min(v[i] for v in old)) + bit
        hi = bounds[i][1] - 2 * (min(v[i] for v in mid) - max(v[i] for v in old)) + bit
        ranges.append(range(ceil(lo / 2), floor(hi / 2) + 1))
    return product(*ranges)


def select_sheets(gaps, support):
    groups = plane_domains(gaps)
    limits = [(min(v[i] for g in gaps for v in g), max(v[i] for g in gaps for v in g)) for i in (0, 1)]
    assert all(hi - lo < F(1, 2) for lo, hi in limits)
    selected = []
    comparisons = 0
    for sheet in SHEETS:
        possible = []
        for endpoint_plane, group in zip(PLANES, groups):
            survivors = group.copy()
            for middle_plane, mid_group in zip(PLANES, groups):
                for mid, old in product(mid_group, support):
                    for shift in translations(limits, mid, old, sheet):
                        projected = shadow(mid, old, sheet, shift, middle_plane, endpoint_plane)
                        rows = elimination_shadow(mid, old, sheet, shift, middle_plane, endpoint_plane)
                        # Check the full projected polygon on every candidate domain, including
                        # empty intersections, by eliminating the two original midpoint variables.
                        for cell in group:
                            exact = polygon(rows, cell)
                            via_edges = polygon(halfplanes(projected), cell) if area2(projected) else []
                            assert area2(exact) == area2(via_edges)
                            assert not area2(exact) or all(
                                a * x + b * y + c <= 0 for x, y in via_edges for a, b, c in rows
                            )
                            comparisons += 1
                        if area2(projected):
                            survivors = remove(survivors, halfplanes(projected))
            possible.extend(survivors)
        selected.append(possible)
    return selected, comparisons


def main():
    cells = sheets()
    base = volume(cells)
    ordinary, added = first_projections(cells)
    gaps = [hull([physical(*v) for v in g]) for g in first_gap(cells)]
    selected, comparisons = select_sheets(gaps, ordinary + added)
    print("independent projection comparisons", comparisons)
    for sheet, pieces in zip(SHEETS, selected):
        print("sheet", sheet, "cells", len(pieces), "doubled area", sum(map(area2, pieces), F(0)) / 2)
    pieces = [[inverse(*v) for v in g] for sheet in selected for g in sheet]
    first, inner = scale(slice_width(pieces), COST), inner_profile()
    added_volume = integrate_jumps([first] + [inner] * 4, CUTOFF) / 4
    assert 4 * added_volume == box_integral(first, inner, 5, CUTOFF)
    assert F("0.00001505476833662") < added_volume < F("0.00001505476833663")
    print("added volume", added_volume)
    with localcontext() as ctx:
        ctx.prec = 60
        measure = decimal(base + added_volume)
        coefficient = 2 * (-measure.ln() / 5).sqrt()
        print(f"normalized volume {(measure.ln()/5).exp():.16f}, coefficient {coefficient:.16f}")
        assert decimal(F("2.18644772407092")) < coefficient < decimal(F("2.18644772407095"))


if __name__ == "__main__":
    main()
