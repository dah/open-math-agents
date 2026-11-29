"""Exact projections and volumes for a three-sheet ten-dimensional block."""

from decimal import localcontext
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd, lcm

from check_linear_gap_profiles import area2, clip, subtract
from check_nested_marker import ETA, V, box_integral, inner_profile, merge
from check_wide_product import Line, Segment, decimal, integrate_jumps, ordinary, scale


HALF = F(1, 2)
KNEE = F(1, 3)
COST = F(21, 20)
CUTOFF = F(141, 50)
SQUARE = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
SHEETS = list(product((0, 1), repeat=2))
WRAPS = list(product(range(-1, 3), range(-1, 2)))


class Form(tuple):
    """Coefficients of an affine form in p_y, q_y, h_z, q_z and the constant."""

    def __add__(self, other):
        return Form(x+y for x, y in zip(self, other, strict=True))

    def __sub__(self, other):
        return Form(x-y for x, y in zip(self, other, strict=True))

    def __neg__(self):
        return Form(-x for x in self)

    def __rmul__(self, scale):
        return Form(scale*x for x in self)

    def __truediv__(self, scale):
        return F(1, scale)*self


PY, QY, H, Q, ONE = [Form(F(i == j) for j in range(5)) for i in range(5)]


def domains(p, q):
    """The two closed polygons that contain all possible first doubled midpoints."""
    diff, h = p-q, p+q
    common = [-p, ETA*ONE-q, -F(11, 20)/V*ONE-diff, diff-F(9, 20)/V*ONE]
    return [common+[diff, h+diff-HALF*ONE, h-F(7, 8)*ONE],
            common+[-diff, h-diff-HALF*ONE, h-F(5, 6)*ONE]]


def bands(t, a):
    """Three closed polygons covering the ordinary set in [0,1]^2."""
    u = a-F(3, 8)*ONE
    yield [-t, t-HALF*ONE] + [sign*u-radius for sign in (-1, 1)
                               for radius in (ONE/4, ONE/4+V*(t-KNEE*ONE)/2)]
    for center in (F(1, 8), F(5, 8)):
        u = a-center*ONE
        yield [HALF*ONE-t, t-(HALF+KNEE)*ONE] + [
            sign*u-radius for sign in (-1, 1)
            for radius in (ONE/8, V*(t-KNEE*ONE)/2, V*((HALF+KNEE)*ONE-t)/2)]


def normalize(rows):
    """Keep the strongest inequality with each oriented primitive normal."""
    strongest = {}
    for row in rows:
        unit = lcm(*(F(x).denominator for x in row))
        integers = [int(x*unit) for x in row]
        common = reduce(gcd, integers[:-1], 0)
        if not common:
            if integers[-1] > 0:
                return [(0,)*(len(row)-1)+(1,)]
            continue
        normal = tuple(x//common for x in integers[:-1])
        offset = F(integers[-1], common)
        strongest[normal] = max(strongest.get(normal, offset), offset)
    return [normal+(offset,) for normal, offset in strongest.items()]


def eliminate(rows):
    """Fourier–Motzkin elimination of the first variable from closed halfspaces."""
    positive = [r for r in rows if r[0] > 0]
    negative = [r for r in rows if r[0] < 0]
    output = [r[1:] for r in rows if r[0] == 0]
    for upper, lower in product(positive, negative):
        output.append([upper[0]*b-lower[0]*a for a, b in zip(upper[1:], lower[1:])])
    return normalize(output)


def polygon(rows, boundary=SQUARE):
    for row in rows:
        boundary = clip(boundary, row)
        if not boundary:
            break
    return boundary


def remove(pieces, rows):
    # The open certificate excludes closed shadows, including degenerate ones.
    # Lines and points do not change the measure being integrated here.
    remaining = []
    for piece in pieces:
        if area2(polygon(rows, piece)):
            remaining.extend(subtract(piece, rows))
        else:
            remaining.append(piece)
    return remaining


def sheets():
    result = []
    feasible_vertices = 0
    for tau, sigma in SHEETS:
        pieces = [polygon([r[2:] for r in cell]) for cell in domains(H-Q, Q)]
        for nt, na in WRAPS:
            t = (KNEE+F(tau, 2)+nt)*ONE-H/2
            a = (F(1, 8)+F(sigma, 2)+na)*ONE+V*(H/2-Q)/2
            for band in bands(t, a):
                pieces = remove(pieces, normalize([r[2:] for r in band]))
        for nt, na in WRAPS:
            t = (KNEE-F(tau, 2)+nt)*ONE-PY-QY+H/2
            a = (F(1, 8)+F(sigma, 2)+na)*ONE+V*((PY-QY)/2-(H/2-Q)/2)
            for yc, band in product(domains(PY, QY), bands(t, a)):
                original = yc+band+[Q-ETA*ONE-QY]
                shadow = eliminate(eliminate(normalize(original)))
                projected = polygon(shadow)
                # Check every vertex of each shadow in the original two y variables.
                # Together with convexity this checks sufficiency throughout it.
                for h, q in projected:
                    fiber = [(a, b, c*h+d*q+e) for a, b, c, d, e in original]
                    assert polygon(fiber)
                    feasible_vertices += 1
                if area2(projected):
                    pieces = remove(pieces, shadow)
        result.append(pieces)
    print('fixed-vertex feasibility checks', feasible_vertices)
    return result


def slice_width(polygons, jacobian=V):
    """Sum the widths at fixed h and apply the transverse Jacobian."""
    pieces = []
    for poly in polygons:
        knots = sorted({x for x, _ in poly})
        for left, right in zip(knots, knots[1:]):
            mid = (left+right)/2
            crossings = []
            for (x, y), (u, w) in zip(poly, poly[1:]+poly[:1]):
                if min(x, u) < mid < max(x, u):
                    slope = (w-y)/(u-x)
                    crossings.append(Line(slope, y-slope*x))
            lower, upper = sorted(crossings, key=lambda f: f(mid))
            width = Line(jacobian*(upper.slope-lower.slope), jacobian*(upper.intercept-lower.intercept))
            pieces.append(Segment(left, right, width))
    return merge(pieces)


def strictly_inside(point, poly):
    h, q = point
    values = [(u-x)*(q-y)-(w-y)*(h-x) for (x, y), (u, w) in zip(poly, poly[1:]+poly[:1])
              if x != u or y != w]
    return bool(values) and (min(values) > 0 or max(values) < 0)


def check_grid(mesh, sets):
    """Independent modular integer test of first-sheet mixed triples and carries."""
    assert mesh % 24 == 0
    # t,a in units of 1/(8*mesh). This predicate includes the true half-open times.
    def ordinary_at(t, a):
        t, a = t % (8*mesh), a % (8*mesh)
        if t < 4*mesh:
            u = abs(a-3*mesh)
            return u < 2*mesh and 8*u < 16*mesh+5*(t-8*mesh//3)
        u = min(abs(a-mesh), abs(a-5*mesh))
        return t < 20*mesh//3 and u < mesh and 8*u < 5*min(t-8*mesh//3, 20*mesh//3-t)

    # Mark every y in the defining domain, independently of the projection code.
    ys = {}
    zs = []
    for h in range(1, mesh):
        for d in range(-mesh//2, mesh//2):
            if not -11*mesh < 40*d < 9*mesh or not 16*abs(d) < 10*h < 16*abs(d)+5*mesh:
                continue
            if (d < 0 and 8*h >= 7*mesh) or (d >= 0 and 6*h >= 5*mesh):
                continue
            q = 5*h-8*d  # units of 1/(10*mesh)
            if q*ETA.denominator <= 10*mesh:
                continue
            ys[h, d] = q
            point = F(h, mesh), F(q, 10*mesh)
            for (tau, sigma), pieces in zip(SHEETS, sets):
                if any(strictly_inside(point, p) for p in pieces):
                    zt = 8*mesh//3-4*h+4*mesh*tau
                    za = mesh+4*d+4*mesh*sigma
                    assert not ordinary_at(zt, za)
                    zs.append((h, d, q, zt, za))
    mixed = carries = 0
    for (hy, dy), qy in ys.items():
        for hz, dz, qz, zt, za in zs:
            if ordinary_at(16*mesh//3-8*hy-zt, 2*mesh+8*dy-za):
                assert (qz-qy)*ETA.denominator > 10*mesh
                mixed += 1
            raw_d = 2*dy-dz
            hx, dx = (2*hy-hz) % mesh, (raw_d+mesh//2) % mesh-mesh//2
            if (hx, dx) in ys:
                assert dx == raw_d and hx+hz >= 2*hy
                carries += hx+hz > 2*hy
    return len(ys), len(zs), mixed, carries


def volume(sets):
    for sheet, pieces in zip(SHEETS, sets):
        print('sheet', sheet, 'cells', len(pieces), 'doubled area',
              V*sum(map(area2, pieces), F(0))/2)
    first, inner = slice_width(sum(sets, [])), inner_profile()
    p = merge(ordinary(F(5, 6), V))
    parts = []
    for left, rest, bound in ((scale(first, COST), inner, CUTOFF), (scale(p, COST), p, CUTOFF/2)):
        integral = integrate_jumps([left]+[rest]*4, bound)
        assert integral == box_integral(left, rest, 5, bound) > 0
        parts.append(integral)
    base = HALF-V/12-1/(8*V)
    block = base**5+parts[0]/4-parts[1]
    print('block volume', block)
    with localcontext() as ctx:
        ctx.prec = 60
        area = (decimal(block).ln()/5).exp()
        print(f'normalized area {area:.16f}\nexponent coefficient {2*(-area.ln()).sqrt():.16f}')
    return block


if __name__ == '__main__':
    cells = sheets()
    measure = volume(cells)
    assert F('0.30230238896352')**5 < measure < F('0.30230238896355')**5
    for n in (24, 48, 72, 96):
        print(f'grid {n}, doubled points, sheets, mixed triples, positive carries', *check_grid(n, cells))
