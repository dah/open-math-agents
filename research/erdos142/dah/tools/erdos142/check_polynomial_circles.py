"""Exact finite checks for the two-grid interpolation and Rankin shell argument."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm, prod


def check_interpolation():
    """All sets of 2 through 6 interpolation nodes in {0,...,11}."""
    node_sets = evaluations = 0
    for degree in range(1, 6):
        for nodes in combinations(range(12), degree + 1):
            width = nodes[-1] - nodes[0]
            multiplier = lcm(*range(1, width + 1)) ** degree
            vandermonde = prod(right - left for left, right in combinations(nodes, 2))
            denominators = [
                prod(i - j for j in nodes if j != i) for i in nodes
            ]
            assert all(multiplier % d == 0 and vandermonde % d == 0 for d in denominators)
            node_sets += 1
            for x in range(12):
                weights = [
                    Fraction(prod(x - j for j in nodes if j != i), denominator)
                    for i, denominator in zip(nodes, denominators)
                ]
                assert all(abs(w) <= 12**degree for w in weights)
                assert all((vandermonde * w).denominator == 1 for w in weights)
                assert all((multiplier * w).denominator == 1 for w in weights)
                for power in range(degree + 1):
                    assert sum(w * i**power for w, i in zip(weights, nodes)) == x**power
                evaluations += 1
    return node_sets, evaluations


def check_separation():
    """Test all rational residues and errors on a denominator-16q grid."""
    checks = 0
    for q in range(1, 65):
        for numerator in range(-q, q + 1):
            for error in range(-2, 3):
                difference = 16 * numerator + error
                norm = min(difference % (16 * q), -difference % (16 * q))
                if norm <= 1:
                    assert numerator % q == 0 and abs(error) == norm
                checks += 1
    return checks


def difference(values, order):
    for _ in range(order):
        values = [b - a for a, b in zip(values, values[1:])]
    return values[0]


def check_shells():
    """Test the vector-valued height identity with binomial coefficients."""
    checks = 0
    for degree in range(1, 6):
        for coefficients in product(range(-2, 3), repeat=degree + 1):
            def point(j, coeffs):
                return sum(c * comb(j, i) for i, c in enumerate(coeffs))

            # The second coordinate uses the reversed coefficient sequence.
            heights = [
                point(j, coefficients) ** 2 + point(j, coefficients[::-1]) ** 2
                for j in range(2 * degree + 1)
            ]
            assert difference(heights, 2 * degree) == comb(2 * degree, degree) * (
                coefficients[0] ** 2 + coefficients[-1] ** 2
            )
            checks += 1
    return checks


def check_coefficient():
    """Compute the slope sum exactly at powers k=2^(5m)."""
    for m in range(1, 201):
        n = 5 * m
        slope = sum(
            -Fraction(1, 2) + Fraction(5 * j, 2 * n) for j in range(m + 1)
        ) / n
        assert slope == -Fraction(1, 20) - Fraction(1, 20 * m)


if __name__ == "__main__":
    node_sets, evaluations = check_interpolation()
    print(f"{node_sets} interpolation node sets, {evaluations} exact evaluations")
    print(f"{check_separation()} rational lattice separation checks")
    print(f"{check_shells()} two-coordinate polynomial height checks")
    check_coefficient()
    print("Coefficient sum checked for k=2^(5m), 1 <= m <= 200")
