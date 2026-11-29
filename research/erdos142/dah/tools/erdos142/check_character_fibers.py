"""Exact volume and integer midpoint checks for the character fibers in twelve dimensions."""

from decimal import localcontext
from fractions import Fraction as F

from check_extra_gap_layer import (
    first_gap, first_projections, hull, inverse, physical, select_sheets, sheets, slice_width,
)
from check_nested_marker import HALF, V, box_integral, merge
from check_wide_product import Line, Segment, decimal, integrate_jumps, ordinary, scale, slices

SLOPE = F(85, 76)
COST = F(81, 82)
CUTOFF = F(193, 54)
PAIRS = 6


def fiber_profile(v):
    """Slice the actual positive half of each symmetric fiber, then double its width."""
    switch, end = F(1, 4)+F(3, 8)/v, HALF+HALF/v
    outer = [Line(v/2, F(0)), Line(-v/2, HALF+v/4)]
    inner = [Line(F(0), F(0)), Line(v/2, -v/4)]
    low = slices((F(0), switch), outer+[Line(F(0), F(1, 4))], inner)
    high = slices((switch, end), outer+[Line(F(0), F(3, 8))], inner+[Line(F(0), F(1, 8))])
    width = merge([Segment(s.left, s.right, Line(2*s.line.slope, 2*s.line.intercept))
                   for s in low+high])
    mass = sum((s.right-s.left)*(s.line(s.left)+s.line(s.right))/2 for s in width)
    assert mass == F(7, 16)-v/16-F(5, 64)/v
    reflected = [Segment(end-s.right, end-s.left, Line(-s.line.slope, s.line(end)))
                 for s in reversed(width)]
    return width, reflected, mass


def first_profiles():
    cells = sheets()
    ordinary_parts, added_parts = first_projections(cells)
    gap = [hull([physical(*v) for v in poly]) for poly in first_gap(cells)]
    added, comparisons = select_sheets(gap, ordinary_parts+added_parts)
    added_cells = [[inverse(*v) for v in poly] for sheet in added for poly in sheet]
    print('first-pair projection comparisons', comparisons)
    return merge(ordinary(F(5, 6), V)), slice_width(sum(cells, [])), slice_width(added_cells)


def integrate(first, other, threshold):
    first = scale(first, COST)
    value = integrate_jumps([first]+[other]*(PAIRS-1), threshold)
    assert value == box_integral(first, other, PAIRS, threshold) > 0
    return value


def volume():
    original, first_q, first_e = first_profiles()
    inner, reflected, area = fiber_profile(SLOPE)
    deleted = integrate(original, reflected, CUTOFF/2)
    marker = integrate(first_q, inner, CUTOFF)/4
    third = integrate(first_e, inner, CUTOFF)/4
    first_area = HALF-V/12-1/(8*V)
    total = first_area*area**(PAIRS-1)-deleted+marker+third
    assert F('0.30446144131204')**PAIRS < total < F('0.30446144131205')**PAIRS
    print('ordinary deletion', deleted, 'second part', marker, 'third part', third)
    print('total rational volume', total)
    with localcontext() as ctx:
        ctx.prec = 60
        normalized = (decimal(total).ln()/PAIRS).exp()
        coefficient = 2*(-normalized.ln()).sqrt()
        print('normalized area', normalized, 'coefficient', coefficient)
    return total


def grid(n, v=SLOPE):
    """Test both carry implications and the weighted height directly in modular coordinates."""
    assert n % 4 == 0
    a, b = v.numerator, v.denominator
    half, scale_t = n//2, 8*a

    def centered(d):
        return (d+half) % n-half

    points = {}
    for h in range(n):
        for d in range(-half, half):
            if 2*b*abs(d) >= a*h or b*abs(centered(2*d)) <= a*(h-half):
                continue
            w = scale_t*h-(2*a+3*b)*n
            u = d if w < 0 else centered(2*d+half)
            if 4*abs(u) >= n:
                continue
            points[h, d] = (w, 8*h*h*n*n*scale_t**2+w*w*u*u)

    triples = carried = restricted = 0
    den = 2*a
    for (hx, dx), (wx, fx) in points.items():
        for hz, dz in points:
            deficit = 2*(a+b)*n-den*(hx+hz)
            target_h = deficit % (den*n)
            target_d = centered(dx+dz+half)
            if 2*b*den*abs(target_d) <= a*target_h:
                assert deficit == target_h
                restricted += 1
        for (hy, dy), (_, fy) in points.items():
            hz, dz = (2*hy-hx) % n, centered(2*dy-dx)
            pt = points.get((hz, dz))
            if pt is None:
                continue
            assert hx+hz >= 2*hy
            assert ((hx-hz)**2*n*n*scale_t**2+wx**2*centered(2*(dx-dz))**2
                    <= 32*(fx+pt[1]-2*fy))
            triples += 1
            carried += hx+hz > 2*hy
    print('mesh', n, 'points', len(points), 'midpoints', triples,
          'positive carries', carried, 'restricted endpoint sums', restricted)


if __name__ == '__main__':
    volume()
    for mesh in (60, 120):
        grid(mesh)
