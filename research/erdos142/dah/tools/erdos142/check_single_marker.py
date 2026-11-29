"""Exact five-dimensional volume and modular checks for the primary circle."""

from decimal import localcontext
from fractions import Fraction as F

from check_nested_marker import box_integral
from check_sheared_fibers import profiles
from check_wide_product import Line, Segment, decimal, integrate_jumps, scale


COST = F(71, 50)
CUTOFF = F(221, 125)
TRIM = F(1, 10**8)
HALF = F(1, 2)


def check_marker(modulus):
    old = set(range(1, (modulus+1)//2))
    new = {z for z in range(modulus) if TRIM < F(2*z, modulus)-1 < HALF}
    assert not old & new
    total = [0]*4
    for x in old | new:
        for y in old | new:
            z = (2*y-x) % modulus
            if z not in old | new:
                continue
            if x in old and y in old and z in old:
                assert x+z == 2*y
                total[0] += 1
            elif x in new and y in new and z in new:
                assert (2*x-modulus)+(2*z-modulus) == 2*(2*y-modulus)
                total[1] += 1
            elif y in new and x in old and z in old:
                assert x+z == 2*y-modulus
                total[2] += 1
            elif y in new and ((x in new) != (z in new)):
                u = 2*y-modulus
                v = 2*(x if x in new else z)-modulus
                assert 2*u < v and 2*u*u < v*v
                total[3] += 1
    return total


def volume():
    width, reflected, area = profiles()
    old = [Segment(F(0), HALF, Line(F(0), F(1)))]
    new = [Segment(TRIM, HALF, Line(F(0), HALF))]

    def integral(marker, side, cutoff):
        first = scale(marker, COST)
        one = integrate_jumps([first, side, side], cutoff)
        two = box_integral(first, side, 3, cutoff)
        assert one == two > 0
        return one

    deleted = integral(old, reflected, CUTOFF/2)
    added = integral(new, width, CUTOFF)
    out = area**2/2-deleted+added
    assert out == F(5029391555349120603061418643441089192798081401628420843,
                    87779246953125000000000000000000000000000000000000000000)
    with localcontext() as ctx:
        ctx.prec = 65
        normalized = (2*decimal(out).ln()/5).exp()
        coefficient = 2*(-normalized.ln()).sqrt()
        assert decimal(F("2.13898147417192")) < coefficient < decimal(F("2.13898147417194"))
        print("ordinary retained", float(area**2/2-deleted), "added", float(added))
        print("volume", out)
        print("normalized area", normalized, "coefficient", coefficient)
    return out


if __name__ == "__main__":
    rows = [check_marker(n) for n in (23, 40, 61, 96, 141, 200)]
    print("marker comparisons by type", [sum(col) for col in zip(*rows)])
    volume()
