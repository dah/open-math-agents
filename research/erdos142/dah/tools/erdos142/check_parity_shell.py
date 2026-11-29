"""Exact checks for polynomial shells with an alternating polynomial term."""

from itertools import product
from math import comb, log, prod


def coefficients(order, smooth):
    values = [0] * (order + smooth + 1)
    for i in range(order + 1):
        for j in range(smooth + 1):
            values[i + j] += (-1)**(order - i) * comb(order, i) * comb(smooth, j)
    return values


def apply(weights, sequence):
    return sum(w * x for w, x in zip(weights, sequence, strict=False))


def identity(values, e, t, modulus=None, top=None):
    linear = apply(coefficients(e, t), values)
    smooth = e + t if t else 0
    squared = apply(coefficients(2 * e, smooth), [x*x for x in values])
    assert 2**(2*t) * squared == 2**smooth * comb(2*e, e) * linear**2
    if modulus is not None:
        assert (linear - 2**t * top) % modulus == 0
    return squared != 0


def select(k, degree):
    choices = []
    for e in range(1, degree + 1):
        admissible = [0] + [t for t in range(1, e + 1) if 3*e+t+1 <= k]
        choices.append(min((sum(map(abs, coefficients(e+1, t))), t) for t in admissible))
    return max(size for size, _ in choices), [t for _, t in choices]


def symbolic_examples():
    count = 0
    for e in range(1, 13):
        for t in range(e + 1):
            k = 3*e+t+1 if t else 2*e+1
            for seed in range(7):
                # Integer-valued polynomials in the Newton basis, of both signs.
                q = [((i+3)**2*(seed+5)+5*i) % 19 - 9 for i in range(e+1)]
                r = [((i+4)**2*(seed+7)+7*i) % 17 - 8 for i in range(t)]
                seq = [sum(v*comb(j, i) for i, v in enumerate(q))
                       + (-1)**j*sum(v*comb(j, i) for i, v in enumerate(r)) for j in range(k)]
                identity(seq, e, t, 1, q[-1])
                count += 1
    return count


def modular_examples(k, e, width_denom, moduli):
    found = alternating = positive = 0
    for m in moduli:
        columns = [[comb(j, p) % m for j in range(k)] for p in range(1, e+1)]
        for terms in product(range(m), repeat=e):
            # Prune by the first e+1 image values before generating the full word.
            starts = [u for u in range(1, (m-1)//width_denom+1)]
            if not starts:
                continue
            for j in range(1, k):
                shift = sum(a*col[j] for a, col in zip(terms, columns)) % m
                starts = [u for u in starts if 0 < (u+shift) % m <= (m-1)//width_denom]
                if not starts:
                    break
            for u in starts:
                seq = [(u+sum(a*col[j] for a, col in zip(terms, columns))) % m for j in range(k)]
                positive += identity(seq, e, 1, m, terms[-1])
                alternating += apply(coefficients(e+1, 0), seq) != 0
                found += 1
    return found, alternating, positive


def designed_grids(k, e, denom):
    count = 0
    for scale in (1, 3, 17):
        m = scale*denom*2**(e+1)*10**5
        for sign in (-1, 1):
            for top in (-2, 0, 3):
                seq = [m//(2*denom) + top*comb(j, e) + sign*(-1)**j*m//2**(e+1)
                       for j in range(k)]
                assert all(0 < denom*x < m for x in seq)
                assert all(apply(coefficients(e+1, 0), seq[j:]) % m == 0 for j in range(k-e-1))
                assert apply(coefficients(e+1, 0), seq) != 0
                assert identity(seq, e, 1, m, apply(coefficients(e, 0), seq)) == bool(top)
                count += 1
    return count


def stages_at_sixteen():
    """Feed square heights of modular quadratics into the quartic stage."""
    assert sum(map(abs, coefficients(3, 1))) == 6
    assert sum(map(abs, coefficients(5, 3))) == 22
    modulus = 2**20 * 3
    count = zero_top = 0
    for seed, sign in product(range(19), (-1, 1)):
        heights = [0]*16
        top_sum = 0
        for i in range(1, 4):
            top = ((seed + 3*i) % 3 - 1) * (seed % 4)
            ordinary = [modulus//6 + i*seed*j + top*comb(j, 2) for j in range(16)]
            u = [q + sign*(-1)**(i+j)*(modulus//8) for j, q in enumerate(ordinary)]
            assert all(0 < 3*x < modulus for x in u)
            assert all(apply(coefficients(3, 0), u[j:]) % modulus == 0 for j in range(13))
            assert apply(coefficients(3, 0), u) != 0
            assert identity(u, 2, 1) == bool(top)
            top_sum += top**2
            heights = [h+x*x for h, x in zip(heights, u)]

        assert all(apply(coefficients(5, 3), heights[j:]) == 0 for j in range(8))
        leading = apply(coefficients(4, 3), heights)
        assert leading == 8*comb(4, 2)*top_sum
        # An integer label vector can lose its top degree while retaining a
        # nonconstant alternating component. The transfer permits exactly this.
        assert leading or len(set(heights)) > 1
        zero_top += leading == 0

        # A second rational circle projection, with actual changes of integer
        # representatives. The heights are congruent modulo m to their small
        # polynomial residuals after expanding the first squares.
        m = modulus//12
        residual = [sum((i*seed*j + ((seed+3*i) % 3-1)*(seed % 4)*comb(j, 2))**2
                        for i in range(1, 4)) for j in range(16)]
        assert all((h-v) % m == 0 for h, v in zip(heights, residual))
        # For smaller directions test the full inherited alternating quadratic.
        for denominator in (m, 100*max(heights)):
            w = denominator//25
            u = [(w+h) % denominator for h in heights]
            if any(x == 0 or 11*x >= denominator for x in u):
                continue
            assert all(apply(coefficients(5, 3), u[j:]) == 0 for j in range(8))
            assert (apply(coefficients(4, 3), u) - leading) % denominator == 0
            identity(u, 4, 3)
            count += 1
    return count, zero_top


if __name__ == "__main__":
    print("Polynomial pairs:", symbolic_examples(), flush=True)
    print("Quadratic modular words, alternating, positive:",
          *modular_examples(8, 2, 3, range(2, 66)), flush=True)
    print("Quartic modular words, alternating, positive:",
          *modular_examples(14, 4, 10, range(11, 18)), flush=True)
    print("Designed nonordinary words:", designed_grids(8, 2, 3) + designed_grids(14, 4, 10))
    print("Two-stage projections and nonconstant lower-degree label cases:", *stages_at_sixteen())
    for k in (8, 14, 15, 16, 26, 27, 28, 32, 64):
        n = (k-1).bit_length()
        degree = 2**(n-2)
        length, filters = select(k, degree)
        print(f"k={k}, D={degree}, interval width=2/{length}, top multiplicity={filters[-1]}")
        if k in (8, 14, 15, 16):
            outer = [log(14/9)] if k == 8 else [log(3/2), log(24/7)]
            print("Exponent coefficient:", n*(2**(n-1)*prod(outer)*log(length/2))**(1/n))
