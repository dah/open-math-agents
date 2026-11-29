"""Rational volume and modular midpoint checks for the one-sided transverse carry."""

from decimal import localcontext
from fractions import Fraction as F
from math import lcm

from check_character_fibers import first_profiles
from check_nested_marker import V, box_integral
from check_wide_product import Line, Segment, decimal, integrate_jumps, scale

J = 2500003
T = F(7, 12)
P = F(3, 4)
COST = F(85, 82)
CUTOFF = F(181, 48)
PAIRS = 6


def profiles(bands):
    margin = 1/F(24*bands)
    width = [
        Segment(F(0), F(1, 2), Line(F(1), F(0))),
        Segment(F(1, 2), T, Line(F(-1), F(1))),
        Segment(T, P, Line(F(1, 2), F(1, 8)-margin)),
        Segment(P, F(1), Line(F(-2), F(2))),
    ]
    mass = sum((s.right-s.left)*(s.line(s.left)+s.line(s.right))/2 for s in width)
    assert mass == F(29, 96)-margin/6
    reflected = [Segment(1-s.right, 1-s.left, Line(-s.line.slope, s.line(F(1))))
                 for s in reversed(width)]
    return width, reflected, mass


def union_volume(width, reflected, area, cost, cutoff):
    old, q, e = first_profiles()
    def integrate(first, other, limit):
        first = scale(first, cost)
        value = integrate_jumps([first]+[other]*(PAIRS-1), limit)
        assert value == box_integral(first, other, PAIRS, limit) > 0
        return value
    base = F(1, 2)-V/12-1/(8*V)
    deleted = integrate(old, reflected, cutoff/2)
    added_q, added_e = (integrate(first, width, cutoff)/4 for first in (q,e))
    total = base*area**(PAIRS-1)-deleted+added_q+added_e
    print('exact two-dimensional area', area)
    print('exact ordinary deletion', deleted, 'second', added_q, 'third', added_e)
    print('exact union volume', total)
    with localcontext() as ctx:
        ctx.prec = 60
        normalized = (decimal(total).ln()/PAIRS).exp()
        print('normalized area', normalized, 'coefficient', 2*(-normalized.ln()).sqrt())
    return total


def volume():
    total = union_volume(*profiles(J), COST, CUTOFF)
    assert F('0.30809581140647')**PAIRS < total < F('0.30809581140648')**PAIRS
    return total


def grid(n, bands):
    """Integer heights use one common denominator across every time band."""
    unit = lcm(n, 24*bands)
    step = unit//n
    T0, P0, margin = 7*unit//12, 3*unit//4, unit//(24*bands)
    band_length = (P0-T0)//bands
    assert (P0-T0) % bands == 0 and 4*margin == band_length
    def centered(d):
        return (d+n//2) % n-n//2
    data = {}
    for h in range(1,n):
        H = h*step
        if H < T0:
            lo, hi, band = 0, T0, 0
        elif H < P0:
            band = (H-T0)//band_length+1
            lo = T0+(band-1)*band_length
            hi = lo+band_length
        else:
            lo, hi, band = P0, unit, bands+1
        if H in (lo,hi):
            continue
        weight = (H-lo)*(hi-H)
        for d in range(-n//2,n//2):
            D = d*step
            if 2*abs(d)>=h or abs(centered(2*d))<=h-n//2:
                continue
            if band == 0:
                if 4*abs(d)>=n:
                    continue
                q = D
            else:
                q = D % (unit//2)
                if band<=bands and D<0 and -D<=unit//8+margin:
                    continue
                if band>bands and not unit//8 < q < 3*unit//8:
                    continue
            energy = 8*H*H*unit**4+weight*weight*q*q
            data[h,d] = band,q,weight,energy
    counts = [0,0,0,0]
    for (hx,dx),(bx,qx,wx,fx) in data.items():
        for (hy,dy),(by,qy,_,fy) in data.items():
            hz,dz = (2*hy-hx) % n,centered(2*dy-dx)
            pt = data.get((hz,dz))
            if pt is None:
                continue
            bz,qz,_,fz = pt
            assert hx+hz >= 2*hy
            if hx+hz == 2*hy and bx == bz:
                assert bx == by and qx+qz >= 2*qy
                counts[2] += 1
                counts[3] += qx+qz > 2*qy
            assert ((hx-hz)**2*step**2*unit**4+wx**2*centered(2*(dx-dz))**2*step**2
                    <= 64*(fx+fz-2*fy))
            counts[0] += 1
            counts[1] += hx+hz > 2*hy
    print('mesh',n,'middle bands',bands,'points',len(data),
          'triples, time carries, single-band unwrapped, positive ordinate carries',*counts)


if __name__ == '__main__':
    volume()
    for mesh, bands in ((60, 3), (120, 1), (120, J)):
        grid(mesh, bands)
