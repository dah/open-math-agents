"""Exact area and real-linear counterexample search for the torus building block."""

from fractions import Fraction as Q
from itertools import product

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


if __name__ == "__main__":
    print(f"area={area()} gain={area()-Q(7, 24)} infeasible carry cases={verify()}")
