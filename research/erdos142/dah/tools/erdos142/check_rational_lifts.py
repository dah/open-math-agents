"""Exact checks for rational approximation of polynomial circle words."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial, floor, prod


def echelon(rows, columns):
    """Reduced row form with rational pivots in the first `columns` positions."""
    result = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for column in range(columns):
        pivot = next((i for i in range(len(pivots), len(result)) if result[i][column]), None)
        if pivot is None:
            continue
        index = len(pivots)
        result[index], result[pivot] = result[pivot], result[index]
        scale = result[index][column]
        result[index] = [value / scale for value in result[index]]
        for i, row in enumerate(result):
            if i != index and row[column]:
                result[i] = [a - row[column] * b for a, b in zip(row, result[index])]
        pivots.append(column)
    return result, pivots


def colorings(length):
    """Enumerate set partitions in order of first occurrence of each color."""
    def extend(colors):
        if len(colors) == length:
            yield colors
        else:
            for color in range(max(colors) + 2):
                yield from extend(colors + (color,))
    yield from extend((0,))


def check_ranks():
    full = deficient = 0
    for colors in colorings(8):
        for degree in (1, 2, 3):
            pairs = [(i, colors.index(c)) for i, c in enumerate(colors) if i != colors.index(c)]
            rows = [[i**p - j**p for p in range(1, degree + 1)] for i, j in pairs]
            reduced, pivots = echelon(rows, degree)
            if len(pivots) == degree:
                full += 1
                continue
            # An unpivoted coefficient freely set to one constructs the polynomial witness.
            free = next(p for p in range(degree) if p not in pivots)
            coefficients = [Fraction(p == free) for p in range(degree)]
            for row, p in zip(reduced, pivots):
                coefficients[p] = -row[free]
            values = [sum(a * i**p for p, a in enumerate(coefficients, 1)) for i in range(8)]
            assert len(set(values)) > 1
            assert all(values[i] == values[j] for i, j in pairs)
            assert len(set(values)) <= len(set(colors))
            deficient += 1
    return full, deficient


def check_recovery():
    tests = 0
    # All independent rows from differences on seven indices. The modular coefficients
    # below make the error small enough to recover the rational model from rounding.
    for degree in (1, 2, 3):
        k = 7
        pairs = list(combinations(range(k), 2))
        for selected in combinations(pairs, degree):
            matrix = [[i**p - j**p for p in range(1, degree + 1)] for i, j in selected]
            # Choose integer right sides independently of the row geometry.
            rhs = [(-1)**i * (i + 2) for i in range(degree)]
            reduced, pivots = echelon([row + [m] for row, m in zip(matrix, rhs)], degree)
            if len(pivots) < degree:
                continue
            coeffs = [row[-1] for row in reduced]
            errors = [Fraction((-1)**p, 10**9 * (p + 1)) for p in range(degree)]
            perturbed = [a + u for a, u in zip(coeffs, errors)]
            observed = [sum(a * b for a, b in zip(row, perturbed)) for row in matrix]
            snapped = [floor(y + Fraction(1, 2)) for y in observed]
            assert snapped == rhs
            noise = max(abs(y - m) for y, m in zip(observed, snapped))
            for x in range(k):
                evaluation_error = abs(sum(e * x**p for p, e in enumerate(errors, 1)))
                assert evaluation_error <= degree**2 * factorial(degree - 1) * k**(degree**2) * noise
            tests += 1
    return tests


def check_factorial():
    tests = 0
    for width in range(2, 13):
        for degree in range(1, min(width, 5) + 1):
            for nodes in combinations(range(width + 1), degree + 1):
                for i in nodes:
                    denominator = abs(prod(i - j for j in nodes if j != i))
                    assert factorial(i) * factorial(width - i) % denominator == 0
                    assert factorial(width) % denominator == 0
                tests += 1
    return tests


def check_coarse_cells():
    tests = 0
    for q in range(2, 13):
        cells = 4 * q
        for a, b, shift in product(range(q), range(q), range(7)):
            model = [Fraction(a * i + b * i**2, q) + Fraction(shift, 7 * cells) for i in range(16)]
            for sign in (-1, 1):
                errors = [Fraction(sign * i**2, 10**5 * cells) for i in range(16)]
                actual = [x + z for x, z in zip(model, errors)]
                if any(min((x * cells) % 1, (-x * cells) % 1) <= Fraction(1, 100) for x in actual):
                    continue
                words = [[floor((x % 1) * cells) for x in values] for values in (actual, model)]
                assert words[0] == words[1]
                assert len(set(words[1])) == len({x % 1 for x in model})
                tests += 1
    return tests


if __name__ == '__main__':
    full, deficient = check_ranks()
    print(f'{full} full-rank partitions and degrees, {deficient} explicit nullspace witnesses')
    print(f'{check_recovery()} independent difference matrices with exact rational recovery')
    print(f'{check_factorial()} sets of interpolation nodes with factorial divisibility')
    print(f'{check_coarse_cells()} trimmed rational and perturbed words with identical cell labels')
    for m in range(1, 401):
        n = 2 * m
        slope = sum(-Fraction(1, 2) + Fraction(j, n) for j in range(m + 1)) / n
        assert slope == -Fraction(1, 8) - Fraction(1, 8 * m)
    print('Coefficient sum checked at k=2^(2m) for 1 <= m <= 400')
