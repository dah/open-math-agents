"""Exact area and real-linear counterexample search for the torus building block."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import isqrt

import z3


def area():
    # Cross-sectional widths in ordinary unit-torus coordinates. A repeated
    # vertical section at a jump has zero area and does not affect the integral.
    trapezoids = [
        (Q(0), Q(1, 3), Q(1, 10), Q(1, 2)),
        (Q(1, 3), Q(1, 2), Q(1, 2), Q(1, 2)),
        (Q(1, 2), Q(13, 24), Q(2, 5), Q(1, 2)),
        (Q(13, 24), Q(5, 8), Q(1, 2), Q(1, 2)),
        (Q(5, 8), Q(5, 6), Q(1, 2), Q(0)),
    ]
    return sum((end - start) * (left + right) / 2
               for start, end, left, right in trapezoids)


def cell(t, v, center):
    # Both coordinates are scaled by 80. v is the transverse displacement.
    if center == 30:
        return z3.And(t >= 0, t < 40, abs_real(v) < 20, 5*abs_real(v) < 20 + 3*t)
    return z3.And(t >= 40, 3*t < 200, abs_real(v) < 10, 5*abs_real(v) < 200 - 3*t,
                  5*abs_real(v) < 3*t - 80)


def abs_real(x):
    return z3.If(x >= 0, x, -x)


def verify():
    assert area() == Q(71, 240) and area() - Q(7, 24) == Q(1, 240)
    tx, ty, tz, vx, vy, vz = z3.Reals("tx ty tz vx vy vz")
    count = 0
    for cx, cy, cz in product([10, 30, 50], repeat=3):
        for carry in [-1, 0, 1]:
            solver = z3.SolverFor("QF_LRA")
            solver.add(cell(tx, vx, cx), cell(ty, vy, cy), cell(tz, vz, cz))
            solver.add(cx + vx + cz + vz - 2*(cy + vy) == 80*carry)
            solver.push()
            solver.add(tx+tz-2*ty == -80)
            assert solver.check() == z3.unsat, solver.model()
            solver.pop()
            count += 1
            if (cx == 30) == (cy == 30) == (cz == 30):
                solver.add(tx+tz == 2*ty)
                solver.add(z3.Or(cx != cz, vx+vz != 2*vy))
                assert solver.check() == z3.unsat, solver.model()
                count += 1
    return count


def grid_height(p, i, j):
    # The stored integer is the scaled piecewise-linear height times p².
    # The strip width is 1/20, so its midpoint has scaled time 42.
    t = 80*i
    for center in (30, 10, 50):
        u = 80*j - p*center
        if center == 30:
            inside = t < 40*p and abs(u) < 20*p and 5*abs(u) < 20*p + 3*t
        else:
            inside = (44*p <= t and 3*t < 200*p and abs(u) < 10*p
                      and 5*abs(u) < min(200*p - 3*t, 3*t - 80*p))
        if inside:
            return 2*t*t + 2*u*u + 12800*p*(t + max(0, t-42*p))
    return None


def check_prime_grid(p):
    heights = {}
    for i, j in product(range(p), repeat=2):
        value = grid_height(p, i, j)
        if value is not None:
            heights[i, j] = value
    inverse = (p+1)//2
    midpoints = 0
    for (x, a), hx in heights.items():
        for (z, b), hz in heights.items():
            mid = ((x+z)*inverse % p, (a+b)*inverse % p)
            if mid in heights:
                assert hx+hz-2*heights[mid] >= 80**2*((x-z)**2 + (a-b)**2)
                midpoints += 1
    return midpoints


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-prime", type=int, default=31)
    args = parser.parse_args()
    print(f"area={area()} gain={area()-Q(7, 24)} infeasible carry cases={verify()}")
    primes = [p for p in range(3, args.max_prime+1, 2)
              if all(p % q for q in range(3, isqrt(p)+1, 2))]
    print(f"prime grids={len(primes)} exact midpoint triples={sum(map(check_prime_grid, primes))}")
