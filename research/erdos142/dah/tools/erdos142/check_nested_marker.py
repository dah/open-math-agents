"""Exact rational volume of the nested ten-dimensional three-term construction."""
from decimal import localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, lcm, prod

from check_wide_product import Line, Segment, decimal, integrate_jumps, ordinary, scale, slices

V = F(5, 4)
INNER_KNEE = F(17, 50)
SHIFT = 1/(2*V) - INNER_KNEE
COST = F(9, 8)
CUTOFF = F(57, 20)
PAIRS = 5
ETA = F(1, 10**8)
HALF = F(1, 2)
ZERO = Line(F(0), F(0))


def merge(segments):
    """Add overlapping slice widths, returning disjoint affine pieces."""
    knots = sorted({x for piece in segments for x in (piece.left, piece.right)})
    result = []
    for a, b in zip(knots, knots[1:]):
        active = [s.line for s in segments if s.left < b and a < s.right]
        if not active:
            continue
        line = Line(sum(f.slope for f in active), sum(f.intercept for f in active))
        if result and result[-1].right == a and result[-1].line == line:
            result[-1] = Segment(result[-1].left, b, line)
        else:
            result.append(Segment(a, b, line))
    return result


def first_profile(v=V, knee=F(1, 3)):
    gamma = 1/(2*v)
    pieces = []
    top = [Line(F(0), F(1, 4)), Line(v/2, -v*ETA)]
    bottom = [Line(F(0), -F(1, 4)), Line(-v/2, F(0))]
    for upper in (False, True):
        bounds = top.copy()
        if upper:
            bounds.append(Line(v/6, -F(1, 3)-2*v*ETA/3))
        pieces.extend(slices((F(0), HALF), bounds, bottom))
        positive = Line(v/2, -v/4)
        negative = Line(-v/2, v/4)
        pieces.extend(slices((HALF, HALF+knee), bounds, bottom+[positive]))
        cap = min(F(1), HALF+knee+gamma/2)
        pieces.extend(slices((HALF, cap), bounds+[negative], bottom))
    return merge(pieces)


def inner_profile(v=V, knee=INNER_KNEE):
    shift = 1/(2*v)-knee
    low = slices((shift, HALF+shift),
                 [Line(F(0), HALF), Line(v, HALF-v*(shift+knee))], [ZERO])
    high = slices((HALF+shift, HALF+knee+shift),
                  [Line(F(0), HALF), Line(2*v, -2*v*(shift+knee)),
                   Line(-2*v, 2*v*(HALF+knee+shift))], [ZERO])
    return merge(low+high)


def box_integral(first, other, m, bound):
    """Simplex integration on every box after changing to common integer units.

    The last m-1 axes are identical. Group their face choices by multiplicity.
    All summands are integers until the normalization at the very end.
    """
    points = [x for s in first+other for x in (s.left, s.right)]
    unit = lcm(bound.denominator, *(x.denominator for x in points))
    denominators = [f.denominator for s in first+other
                    for f in (s.line(s.left), s.line(s.right), s.line.slope/unit)]
    weight = lcm(*denominators)
    denom = factorial(2*m)
    denominators_by_degree = [denom//factorial(m+j) for j in range(m+1)]

    def faces(profile):
        return [(int(x*unit), sign, int(s.line(x)*weight), int(s.line.slope*weight/unit))
                for s in profile for x, sign in ((s.left, 1), (s.right, -1))]

    first_faces, other_faces = faces(first), faces(other)
    answer = 0
    for indices in combinations_with_replacement(range(len(other_faces)), m-1):
        count = factorial(m-1)//prod(factorial(indices.count(i)) for i in set(indices))
        basis = [other_faces[i] for i in indices]
        remainder = int(bound*unit)-sum(face[0] for face in basis)
        if remainder <= 0:
            continue
        for point, sign, value, slope in first_faces:
            radius = remainder-point
            if radius <= 0:
                continue
            polynomial = [value, slope]
            for _, orientation, start_value, derivative in basis:
                sign *= orientation
                new = [0]*(len(polynomial)+1)
                for j, coefficient in enumerate(polynomial):
                    new[j] += coefficient*start_value
                    new[j+1] += coefficient*derivative
                polynomial = new
            answer += sign*count*sum(coef*radius**(m+j)*denominators_by_degree[j]
                                     for j, coef in enumerate(polynomial))
    return F(answer, denom*(unit*weight)**m)


def compute():
    p = merge(ordinary(F(5, 6), V))
    inner, first = inner_profile(), first_profile()
    parts = []
    for tag, marker, secondary, limit in [('inserted doubles', first, inner, CUTOFF),
                                          ('ordinary deletion', p, p, CUTOFF/2)]:
        lead = scale(marker, COST)
        value = integrate_jumps([lead]+[secondary]*(PAIRS-1), limit)
        assert value == box_integral(lead, secondary, PAIRS, limit) > 0
        parts.append(value)
        print(f'{tag} = {value}')
    area = HALF - V/12 - 1/(8*V)
    volume = area**PAIRS+parts[0]/4-parts[1]
    print(f'block measure = {volume}')
    with localcontext() as ctx:
        ctx.prec = 55
        normalized = (decimal(volume).ln()/PAIRS).exp()
        print(f'normalized area = {normalized:.15f}')
        print(f'exponent coefficient = {2*(-normalized.ln()).sqrt():.15f}')
    return volume


def grid(m):
    """Test the geometry independently with integer time and ordinate coordinates."""
    assert m % 24 == 0 and V == F(5, 4)
    # Actual time and ordinate are measured in units of 1/(8m).
    def ordinary_band(t, a):
        if t < 4*m:
            dist = abs(a-3*m)
            return int(dist < 2*m and 8*dist < 16*m+5*(t-8*m//3))
        if t < 20*m//3:
            dist = min(abs(a-m), abs(a-5*m))
            return 2*int(dist < m and 8*dist < 5*min(t-8*m//3, 20*m//3-t))
        return 0

    ordinary_points = [(s, a) for s in range(1, 5*m//6+1) for a in range(m)
                       if ordinary_band(20*m//3-8*s, 8*a)]
    safe_pairs = 0
    for s, a in ordinary_points:
        for t, b in ordinary_points:
            h = (s+t) % m
            d = (a+b+m//4) % m-m//2
            if 8*abs(d) <= 5*h or 3*h > 2*m:
                assert s+t == h
                safe_pairs += 1

    points = {}
    for h in range(1, m):
        for d in range(-m//4+1, m//4):
            if 8*abs(d) >= 5*h or 10*h >= 16*abs(d)+5*m:
                continue
            if 6*h >= 5*m and (d >= 0 or 30*h >= 31*m):
                continue
            # p, q multiplied by 10m.
            p, q = 5*h+8*d, 5*h-8*d
            if q*ETA.denominator < 10*m:
                continue
            upper = (2*q-p-8*m)*ETA.denominator >= 20*m
            for sheet in range(1+upper):
                assert not ordinary_band((8*m//3-4*h) % (8*m),
                                         (m+4*d+4*m*sheet) % (8*m))
            points[h,d] = q, upper

    mixed = carries = wrapped_low = 0
    for (hy,dy), (qy,_) in points.items():
        for (hz,dz), (qz,upper) in points.items():
            raw_d = 2*dy-dz
            hx, dx = (2*hy-hz) % m, (raw_d+m//2) % m-m//2
            if (hx,dx) in points:
                assert dx == raw_d and hx+hz >= 2*hy
                carries += hx+hz > 2*hy
            raw_t = 8*m//3-8*hy+4*hz
            if raw_t < -4*m:
                wrapped_low += 1
                assert not upper and 2*dy-dz < 0
            for sheet in range(1+upper):
                a = (m+8*dy-4*dz+4*m*sheet) % (8*m)
                if ordinary_band(raw_t % (8*m), a):
                    assert raw_t >= 0 and (qz-qy)*ETA.denominator > 10*m
                    mixed += 1
    return safe_pairs, mixed, carries, wrapped_low


if __name__ == '__main__':
    block = compute()
    assert F('0.30187987022373')**PAIRS < block < F('0.30187987022375')**PAIRS
    for mesh in (24, 48, 72, 96):
        print(f'grid {mesh}, safe pairs, mixed triples, positive carries, wrapped low candidates',
              *grid(mesh), flush=True)
