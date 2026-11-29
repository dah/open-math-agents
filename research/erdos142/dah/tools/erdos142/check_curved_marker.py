"""Exact volumes for the three-term construction with transverse-dependent time intervals."""
from decimal import localcontext
from fractions import Fraction as F

from check_wide_product import (HALF, Line, Segment, decimal, integrate_boxes, integrate_jumps,
                                marker_bounds, ordinary, scale, slices)

V = F(191, 153)
CAP = F(2, 3)
COST = F(58, 59)
CUTOFF = F(213, 170)
ETA = F(1, 10**8)


def curved(v, sheet):
    upper, lower = marker_bounds(None, v)
    if sheet:
        upper.append(Line(v/2, -v*ETA))
    if sheet == 'upper':
        # q >= 1/(2v) + p/2 + eta, with p=h/2+d/v and q=h/2-d/v.
        upper.append(Line(v/6, -F(1,3)-2*v*ETA/3))
    below = slices((F(0), HALF), upper, lower)
    # At h>1/2 the middle transverse interval |d| <= v*(h-1/2)/2 is omitted.
    outer = Line(v/2, -v/4)
    inner = Line(-v/2, v/4)
    return (below + slices((HALF, CAP), upper, lower+[outer])
            + slices((HALF, CAP), upper+[inner], lower))


def possible_endpoint(v):
    """Only these ordinary transverse positions can have another ordinary endpoint."""
    profile = ordinary(CAP, v)
    threshold = 1-HALF/v
    trimmed = []
    for piece in profile:
        a, b, line = piece.left, piece.right, piece.line
        if a < threshold:
            trimmed.append(Segment(a, min(b, threshold), line))
        if b > threshold:
            clipped = Line(line.slope-v, line.intercept+v-HALF)
            trimmed.append(Segment(max(a, threshold), b, clipped))
    return trimmed


def volume(v=V, cost=COST, cutoff=CUTOFF, pairs=3, verify=True):
    rest = curved(v, None)
    values = []
    for label in ('lower', 'upper', 'deletion'):
        if label == 'deletion':
            base = possible_endpoint(v)
            profiles = [scale(base, cost)] + [base]*(pairs-1)
            bound = cutoff/2
        else:
            first = curved(v, label)
            profiles = [scale(first, cost)] + [rest]*(pairs-1)
            bound = cutoff
        value = integrate_jumps(profiles, bound)
        if verify:
            assert value == integrate_boxes(profiles, bound) > 0
            print(f'{label} integral = {value}')
        values.append(value)
    a = HALF-v/12-1/(8*v)
    return a**pairs + (values[0]+values[1])/4 - values[2]


def geometry_grid(m, v=V):
    """Enumerate midpoint and endpoint on the grid h,d in (1/m)Z."""
    assert m % 3 == 0
    vn, vd = v.as_integer_ratio()
    points = {}
    for h in range(1, 2*m//3):
        for d in range(-m//4, m//4+1):
            if 4*abs(d) >= m or 2*vd*abs(d) >= vn*min(h,m-h):
                continue
            if 2*vn*h >= 4*vd*abs(d)+vn*m:
                continue
            p, q = vn*h+2*vd*d, vn*h-2*vd*d
            lower = q*ETA.denominator >= 2*vn*m
            upper = lower and (2*q-p-2*vd*m)*ETA.denominator >= 4*vn*m
            points[h,d] = (p,q,lower,upper)

    def ordinary_band(t, a):
        # Actual torus time and ordinate have common denominator 8m.
        if t < 4*m:
            u = abs(a-3*m)
            if u < 2*m and 2*vd*u < 4*m*vd+vn*(t-8*m//3):
                return 1
        elif t < 20*m//3:
            u = min(abs(a-m),abs(a-5*m))
            if u < m and 2*vd*u < vn*min(t-8*m//3,20*m//3-t):
                return 2
        return 0

    # Independently test the ordinary-endpoint restrictions, including the
    # choice of integer representative for the sum of the time deficits.
    ordinary_points = []
    for s in range(1, 5*m//6+1):
        for a in range(m):
            band = ordinary_band(20*m//3-8*s, 8*a)
            if band:
                central = band == 1 and 4*vd*abs(a-3*m//8) <= vd*m-2*vn*(m-s)
                ordinary_points.append((s,a,central))
    endpoint_pairs = 0
    for s,a,central in ordinary_points:
        for t,b,other_central in ordinary_points:
            h = (s+t) % m
            d = (a+b+m//4) % m-m//2
            if (h,d) in points:
                assert s+t == h and not (central or other_central)
                endpoint_pairs += 1

    triples = carries = low_edges = high_edges = 0
    for (hy,dy), (py,qy,ly,_) in points.items():
        for (hz,dz), (pz,qz,lz,uz) in points.items():
            hx = (2*hy-hz) % m
            raw_d = 2*dy-dz
            dx = (raw_d+m//2) % m-m//2
            if (hx,dx) in points:
                assert dx == raw_d and hx+hz >= 2*hy
                assert points[hx,dx][1]+qz >= 2*qy
                triples += 1
                carries += hx+hz > 2*hy
            if not (ly and lz):
                continue
            raw_t = 8*m//3-8*hy+4*hz
            t = raw_t % (8*m)
            for sheet in range(1+uz):
                a = (m+8*dy-4*dz+4*m*sheet) % (8*m)
                band = ordinary_band(t,a)
                if not band:
                    continue
                assert t == raw_t and (qz-qy)*ETA.denominator > 2*vn*m
                if band == 2:
                    assert pz > 2*py and qz > 2*qy
                    high_edges += 1
                else:
                    assert pz > 2*py if sheet else qz > 2*qy
                    low_edges += 1
    return triples, carries, low_edges, high_edges, endpoint_pairs


if __name__ == '__main__':
    block = volume()
    assert F('0.29759645346')**3 < block < F('0.29759645347')**3
    with localcontext() as ctx:
        ctx.prec = 55
        area = (decimal(block).ln()/3).exp()
        coefficient = 2*(-area.ln()).sqrt()
        print(f'block volume = {block}')
        print(f'normalized area = {area:.15f}\nexponent coefficient = {coefficient:.15f}')
    for m in (24,48,72,96):
        print(f'grid {m}, triples, positive carries, low/high mixed cases, ordinary endpoint pairs:',
              *geometry_grid(m), flush=True)
