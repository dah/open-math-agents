"""Check the weighted simplex volumes and the ten-dimensional comparison exactly."""

from fractions import Fraction as Q
from math import comb, factorial, isqrt, log, sqrt


def truncated_simplex(m, h):
    """Integral of the product of m coordinates in [0,1]^m with sum at most h."""
    return sum(
        (-1)**j * comb(m, j) * sum(
            comb(j, k) * (h - j)**(2*m - j + k) / factorial(2*m - j + k)
            for k in range(j + 1)
        )
        for j in range(min(m, int(h)) + 1)
    )


def convolution_pieces(m):
    """A second computation by integrating one variable on [0,1] at a time."""
    # Each coefficient c at (j,k) denotes c*(x-j)_+^k, starting with the step at zero.
    terms = {(0, 0): Q(1)}
    for _ in range(m):
        next_terms = {}
        for (shift, power), value in terms.items():
            # Integral from 0 to infinity, less the tail from 1 to infinity.
            second = value / ((power + 1)*(power + 2))
            for key, add in (
                ((shift, power + 2), second),
                ((shift + 1, power + 2), -second),
                ((shift + 1, power + 1), -value / (power + 1)),
            ):
                next_terms[key] = next_terms.get(key, Q(0)) + add
        terms = next_terms
    return terms


def evaluate(terms, x):
    return sum(value * max(Q(0), x - shift)**power for (shift, power), value in terms.items())


def main():
    m, h, length = 4, Q(29, 12), Q(1, 3)
    terms = convolution_pieces(m)
    for i in range(97):
        x = Q(i, 24)
        assert truncated_simplex(m, x) == evaluate(terms, x)
    assert evaluate(terms, Q(4)) == Q(1, 2**m)

    # The fourth power of sqrt(3/2) is rational.
    scale = Q(9, 4)*length**8
    marker = scale*truncated_simplex(m, h)/24
    removed = 16*scale*truncated_simplex(m, h/2)
    denominator = 10**25
    radical = isqrt(6*denominator**2)
    assert radical**2 < 6*denominator**2 < (radical + 1)**2
    area_low = Q(1, 2) - Q(radical + 1, 12*denominator)
    area_high = Q(1, 2) - Q(radical, 12*denominator)
    volume_low = area_low**5 + marker - area_high*removed
    volume_high = area_high**5 + marker - area_low*removed
    lower, upper = Q(29587786869, 10**11), Q(29587786871, 10**11)
    two_band_upper = Q(11835051546413, 40000000000000)
    assert two_band_upper < lower
    assert lower**5 < volume_low < volume_high < upper**5
    assert marker > area_high*removed
    print(f"marker volume = {marker}")
    print(f"removed four-pair volume upper bound = {removed}")
    print(f"effective two-dimensional area is between {lower} and {upper}")
    print(f"exponent coefficient is between {2*sqrt(-log(float(upper))):.12f} "
          f"and {2*sqrt(-log(float(lower))):.12f}")


if __name__ == "__main__":
    main()
