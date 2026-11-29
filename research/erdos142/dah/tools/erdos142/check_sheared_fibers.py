"""Verify the sheared planar fibers, their twelve-dimensional volume and physical midpoints."""

from fractions import Fraction as F
from math import ceil, floor, lcm

from check_nested_marker import merge
from check_oriented_fibers import union_volume
from check_wide_product import Line, Segment, slices

V = F(52, 49)
DELTA = F(7, 160)
MARGIN = F(1, 10**8)
CUTOFF = F(439, 120)
HALF = F(1, 2)
W = V/4
END = HALF+HALF/V
A_RISE = (1-3*W-DELTA)/2
A_START = A_RISE/3
A_LOWER = (W-DELTA)/2
A_END = (HALF-W+DELTA)/2


def time(a):
    return HALF+2*a/V


def profiles():
    start, stop = time(A_START), time(A_END)
    zero = Line(F(0), F(0))
    level = Line(V/2, -W+MARGIN)
    early = slices((F(0), HALF), [Line(V,F(0)),Line(F(0),HALF)], [zero])
    low = [Segment(HALF, start, Line(-V, HALF+V/2))]
    pos = slices((start, stop), [Line(V/2, DELTA), Line(-V/2, HALF+W),
                                Line(F(0), (1-W+DELTA)/2)], [level])
    neg = slices((start, stop), [Line(V/2, -DELTA)], [level,Line(F(0), A_LOWER+MARGIN)])
    tail = [Segment(stop, END, Line(-2*V,1+V))]
    width = merge(early+low+pos+neg+tail)
    mass = sum((s.right-s.left)*(s.line(s.left)+s.line(s.right))/2 for s in width)
    ideal = F(1,4)+1/(16*V)-(1-3*W-DELTA)**2/(6*V)-(DELTA+F(1,4)-W)**2/V
    assert mass == ideal-2*MARGIN*(stop-start)
    reflected = [Segment(END-s.right, END-s.left, Line(-s.line.slope, s.line(END)))
                 for s in reversed(width)]
    return width, reflected, mass


def centered(x):
    return x-floor(x+HALF)


def physical_grid(n, margin):
    """Generate points in the physical torus and perform all triple tests modulo n."""
    bands = ceil((A_END-A_START)/margin)
    slab = (A_END-A_START)/bands
    points = {}
    coordinate_scales = set()
    for i in range(1,n):
        h = F(i,n)
        if h>=END:
            continue
        a = V*h/2-W
        if a<A_START:
            b, lo, hi = 0,F(0),time(A_START)
        elif a<A_END:
            b = (a-A_START)//slab+1
            lo, hi = time(A_START+(b-1)*slab), time(A_START+b*slab)
        else:
            b, lo, hi = bands+1,time(A_END),END
        if h in (lo,hi):
            continue
        weight = (h-lo)*(hi-h)
        for j in range(n):
            d = centered(F(j,n)-2*DELTA*h)
            e = d+DELTA
            if 2*abs(d)>=V*h or abs(centered(2*e))<=V*(h-HALF):
                continue
            if b==0:
                if abs(d)>=F(1,4):
                    continue
                q = d
            elif b<=bands:
                upper = min(W+a+DELTA,HALF-a,(1-W+DELTA)/2)
                if not (a+margin<e<upper or max(a,A_LOWER)+margin<-e<W+a-DELTA):
                    continue
                q = e if e>0 else HALF+e
            else:
                if not a<abs(e)<HALF-a:
                    continue
                q = e if e>0 else HALF+e
            energy = 8*h*h+(weight*q)**2
            points[i,j] = b,q,weight**2,energy
            coordinate_scales.update((q.denominator,(weight**2).denominator,energy.denominator))
    unit = lcm(*coordinate_scales)
    data = {s:(b,int(q*unit),int(w*unit),int(f*unit)) for s,(b,q,w,f) in points.items()}
    # Each entry records whether the target for an endpoint pair in this time row
    # obeys its cone. Its physical ordinate is the sum of the grid ordinates.
    allowed = []
    for i in range(2*n):
        total_s = 2*END-F(i,n)
        target_h = total_s % 1
        allowed.append((total_s==target_h,[
            2*abs(centered(HALF+2*DELTA*(2*END-1-target_h)-F(j,n)))<=V*target_h
            for j in range(n)]))
    triples = wrapped = lifted = restricted = 0
    for (hx,dx),(bx,qx,wx,fx) in data.items():
        for hz,dz in data:
            ordinary, mask = allowed[hx+hz]
            if mask[(dx+dz)%n]:
                assert ordinary
                restricted += 1
        for (hy,dy),(by,qy,_,fy) in data.items():
            hz,dz = (2*hy-hx)%n,(2*dy-dx)%n
            pt = data.get((hz,dz))
            if pt is None:
                continue
            bz,qz,_,fz = pt
            assert hx+hz>=2*hy
            if hx+hz==2*hy and bx==bz:
                assert bx==by and qx+qz>=2*qy
                lifted += qx+qz>2*qy
            doubled = (2*(dx-dz)+n//2)%n-n//2
            assert (hx-hz)**2*unit+wx*doubled**2 <= 128*n*n*(fx+fz-2*fy)
            triples += 1
            wrapped += hx+hz>2*hy
    print('mesh',n,'slabs',bands,'points',len(points),'triples',triples,
          'time carries',wrapped,'positive local ordinate carries',lifted,
          'restricted endpoint sums',restricted)


if __name__ == '__main__':
    volume = union_volume(*profiles(), F(1), CUTOFF)
    assert F('0.30982668679826')**6 < volume < F('0.30982668679828')**6
    for n, margin in ((60,F(1,50)), (120,MARGIN)):
        physical_grid(n, margin)
