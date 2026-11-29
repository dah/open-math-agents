"""Project two primary additions for a product of sheared torus pairs with rational arithmetic."""

from decimal import localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import ceil, floor

from check_compressed_marker import separated
from check_extra_gap_layer import (
    area2, elimination_shadow, halfplanes, hull, shadow, translations,
)
from check_nested_marker import ETA, box_integral
from check_projected_marker import H, ONE, Q, SHEETS, polygon, remove, slice_width
from check_sheared_fibers import A_END, A_LOWER, A_START, DELTA, END, MARGIN, V, W, profiles, time
from check_wide_product import decimal, integrate_jumps, scale

HALF = F(1, 2)
SHEAR = 2*DELTA
TIME_ORIGIN = 1/V
ANGLE_ORIGIN = HALF+SHEAR/V
BETA = F(35, 31)
RECTANGLE = [(F(-2), F(-2)), (F(2), F(-2)), (F(2), F(2)), (F(-2), F(2))]
COST = F(87, 91)
CUTOFF = F(143, 47)
PAIRS = 5


def from_forms(forms):
    """H and Q are the two free variables of these affine forms."""
    return hull(polygon([f[2:] for f in forms], RECTANGLE))


def primary_ordinary():
    h = H
    d = Q-SHEAR*h
    e, a = d+DELTA*ONE, V*h/2-W*ONE
    cone = [-h, h-END*ONE, 2*d-V*h, -2*d-V*h]
    low = [d-ONE/4, -d-ONE/4]
    cells = [from_forms(cone+low+[h-HALF*ONE])]
    for sign in (-1, 1):
        cells.append(from_forms(cone+low+[HALF*ONE-h, h-time(A_START)*ONE, a-sign*e]))
    middle = [time(A_START)*ONE-h, h-time(A_END)*ONE]
    positive = [a+MARGIN*ONE-e, e-(W+DELTA)*ONE-a, e-HALF*ONE+a, e-(1-W+DELTA)/2*ONE]
    negative = [a+MARGIN*ONE+e, (A_LOWER+MARGIN)*ONE+e, -e-(W-DELTA)*ONE-a]
    for transverse in (positive, negative):
        cells.append(from_forms(cone+middle+transverse))
    for sign in (-1, 1):
        cells.append(from_forms(cone+[time(A_END)*ONE-h, a-sign*e, sign*e-HALF*ONE+a]))
    return cells


def physical(cell):
    return hull((TIME_ORIGIN-h, ANGLE_ORIGIN+d) for h,d in cell)


def candidate_domain():
    h, d = H, Q
    center, minimum, offset = F(-1,16), F(1,240), F(-1,140)
    common = [-h, h-ONE, d-(center+F(1,4))*ONE, (center-F(1,4))*ONE-d,
              2*(d+SHEAR*h)-V*h, -2*(d+SHEAR*h)-V*h]
    cells = []
    for sign, slope, cap in ((-1,F(13,8),F(16,17)), (1,F(33,14),F(1))):
        height = offset*ONE+sign*slope*(d-minimum*ONE)
        cells.append(physical(from_forms(common+[sign*(minimum*ONE-d), height-h,
                                                 h-height-HALF*ONE, h-cap*ONE])))
    return cells


def sheet_regions(domain, support, plane):
    bounds = [(min(v[i] for cell in domain for v in cell), max(v[i] for cell in domain for v in cell))
              for i in (0,1)]
    result, checks = [], 0
    for sheet in SHEETS:
        survivors = domain.copy()
        for mid, old in product(domain, support):
            for shift in translations(bounds, mid, old, sheet):
                # Compare the projected product edges against direct elimination
                # of both unknown midpoint coordinates in the original inequalities.
                projected = shadow(mid, old, sheet, shift, plane, plane)
                rows = elimination_shadow(mid, old, sheet, shift, plane, plane)
                contour = halfplanes(projected) if area2(projected) else []
                for cell in domain:
                    direct = polygon(rows, cell)
                    via_edges = polygon(contour, cell) if contour else []
                    assert area2(direct) == area2(via_edges)
                    assert not area2(direct) or all(a*x+b*y+c<=0 for a,b,c in rows for x,y in via_edges)
                    checks += 1
                if contour:
                    survivors = remove(survivors, contour)
        result.append([hull(cell) for cell in survivors])
    print('projected area checks', checks, 'doubled areas', [float(sum(map(area2,s))/2) for s in result])
    return result


def missing_sums(ordinary, added):
    h, d = H, Q
    target = d+SHEAR*h
    domain = physical(from_forms([-h, h-ONE, 2*target-V*h, -2*target-V*h,
                                  target-ONE/2, -target-ONE/2]))
    gaps, supports = [domain], []
    for left,right in [*product(ordinary,added), *combinations_with_replacement(added,2)]:
        shifts = []
        for i in (0,1):
            lo = min(v[i] for v in domain)-max(v[i] for v in left)-max(v[i] for v in right)
            hi = max(v[i] for v in domain)-min(v[i] for v in left)-min(v[i] for v in right)
            shifts.append(range(ceil(lo),floor(hi)+1))
        for dr,da in product(*shifts):
            summed = hull((x+u+dr, y+v+da) for x,y in left for u,v in right)
            gaps = remove(gaps, halfplanes(summed))
            supports.append((left,right,(dr,da)))
    assert all(separated(gap,*support) for gap in gaps for support in supports)
    print('gap cells',len(gaps),'translated sum supports',len(supports),
          'gap area',float(sum(map(area2,gaps))/2))
    return [hull(gap) for gap in gaps]


def merge_convex_neighbors(cells):
    """Group disjoint interiors only when the union has the full convex-hull area."""
    merged = []
    for cell in cells:
        while True:
            for i, other in enumerate(merged):
                joined = hull(cell+other)
                if area2(joined) == area2(cell)+area2(other):
                    merged.pop(i)
                    cell = joined
                    break
            else:
                break
        merged.append(cell)
    return merged


def primary_profiles():
    ordinary = primary_ordinary()
    first = sheet_regions(candidate_domain(), ordinary, (-HALF,-BETA,F(0)))
    added = [hull(((x+i)/2,(y+j)/2) for x,y in cell)
             for (i,j),group in zip(SHEETS,first) for cell in group]
    gaps = merge_convex_neighbors(missing_sums(ordinary,added))
    assert all(max(v[i] for g in gaps for v in g)-min(v[i] for g in gaps for v in g)<HALF for i in (0,1))
    final = sheet_regions(gaps, ordinary+added, (F(0),F(-1),F(0)))
    widths = []
    for groups in (first,final):
        cells = [[(TIME_ORIGIN-x,y-ANGLE_ORIGIN) for x,y in p] for g in groups for p in g]
        widths.append(slice_width(cells,jacobian=F(1)))
    return widths, sum(map(area2,ordinary))/2


def main():
    (q,e),primary_area = primary_profiles()
    width, reflected, area = profiles()
    assert area == primary_area
    def integral(first, secondary, limit):
        first = scale(first,COST)
        result = integrate_jumps([first]+[secondary]*(PAIRS-1),limit)
        assert result == box_integral(first,secondary,PAIRS,limit) > 0
        return result
    deleted = integral(reflected, reflected, CUTOFF/2)
    q_volume = integral(q,width,CUTOFF)/4
    e_volume = integral(e,width,CUTOFF)/4
    volume = area**PAIRS-deleted+q_volume+e_volume
    assert F('0.31197741154457')**PAIRS < volume < F('0.31197741154459')**PAIRS
    with localcontext() as ctx:
        ctx.prec = 60
        normalized = (decimal(volume).ln()/PAIRS).exp()
        print('ordinary deletion',float(deleted),'second',float(q_volume),'third',float(e_volume))
        print('exact volume',volume)
        print('normalized area',normalized,'coefficient',2*(-normalized.ln()).sqrt())
    return volume


if __name__ == '__main__':
    main()
