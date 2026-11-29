"""Independent SMT check of the four real quadratic arc domains. Requires z3-solver."""

from fractions import Fraction

import z3


def third(values, i):
    return values[i+3] - 3*values[i+2] + 3*values[i+1] - values[i]


def check(length, circumference, wide, expected):
    solver = z3.Solver()
    solver.set(random_seed=142)
    charts = [z3.Int(f"c{i}") for i in range(length)]
    values = [z3.Real(f"u{i}") for i in range(length)]
    for c, u in zip(charts, values):
        radius = z3.If(c == 0, z3.RealVal(str(wide)), z3.RealVal("1/8"))
        solver.add(0 <= c, c < circumference, -radius < u, u < radius)
    defects = [z3.Int(f"d{i}") for i in range(length - 3)]
    for i, d in enumerate(defects):
        solver.add(-1 <= d, d <= 1, third(values, i) == d)
        solver.add((third(charts, i) + d) % circumference == 0)
    solver.add(z3.Or([d != 0 for d in defects]))
    # With every chart narrow, each third difference has magnitude strictly below one.
    solver.add(z3.Or([c == 0 for c in charts]))
    result = solver.check()
    print(f"k={length}, b={circumference}, special radius={wide}, result={result}", flush=True)
    assert result == expected


if __name__ == "__main__":
    check(8, 12, Fraction(7, 40), z3.unsat)
    check(9, 12, Fraction(5, 24), z3.unsat)
    check(12, 8, Fraction(5, 24), z3.unsat)
    check(14, 4, Fraction(5, 24), z3.unsat)
    check(8, 12, Fraction(7001, 40000), z3.sat)
