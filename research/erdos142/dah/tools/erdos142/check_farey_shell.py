"""Check the finite filters for the Farey-step shell bound using integers."""

from math import gcd


def convolve(left, right):
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                product[i + j] += a * b
    return product


def compact_filter(order):
    kernel = [1]
    for r in range(order // 2 + 1, order + 1):
        # Another unshortened factor, of length 3s, supplies the missing s.
        if r % 2 == 0 and 3 * (r // 2) <= order:
            s = r // 2
            kernel = convolve(kernel, [1] + [0] * (s - 1) + [1])
        else:
            kernel = convolve(kernel, [1] * r)
    square = convolve(kernel, kernel)
    return convolve([1, -2, 1], square), sum(square)


def phi(q):
    return sum(gcd(i, q) == 1 for i in range(1, q + 1))


def divide_monic(poly, divisor):
    remainder = poly[:]
    quotient = [0] * (len(poly) - len(divisor) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = value = remainder[i + len(divisor) - 1]
        if value:
            for j, d in enumerate(divisor):
                remainder[i + j] -= value * d
    assert not any(remainder)
    return quotient


def verify_classes(weights, order):
    for q in range(1, order + 1):
        for a in range(q):
            assert sum(weights[a::q]) == 0
            assert sum(i * weights[i] for i in range(a, len(weights), q)) == 0


def test_filters():
    cyclotomics = {}
    minimum = [1]
    rows = 0
    for order in range(1, 37):
        poly = [-1] + [0] * (order - 1) + [1]
        for j, previous in cyclotomics.items():
            if order % j == 0:
                poly = divide_monic(poly, previous)
        cyclotomics[order] = poly
        minimum = convolve(minimum, poly)
        minimal_filter = convolve(minimum, minimum)
        assert len(minimal_filter) == 1 + 2 * sum(phi(q) for q in range(1, order + 1))
        verify_classes(minimal_filter, order)
        weights, scale = compact_filter(order)
        assert sum(abs(w) for w in weights) <= 4 * scale
        assert sum(i**2 * w for i, w in enumerate(weights)) == 2 * scale
        verify_classes(weights, order)
        assert len(minimal_filter) <= len(weights)
        rows += sum(range(1, order + 1))
    return rows


def test_orbits():
    count = nonrational = 0
    for order in range(1, 8):
        weights, scale = compact_filter(order)
        for modulus in range(2, 83):
            for step in range(modulus):
                candidates = []
                for q in range(1, order + 1):
                    residue = (q * step) % modulus
                    signed = min((residue, residue - modulus), key=abs)
                    if abs(signed) * (order + 1) <= modulus:
                        candidates.append((q, signed))
                assert candidates
                for start in range(1, modulus):
                    orbit = [(start + i * step) % modulus for i in range(len(weights))]
                    if not all(0 < u * (order + 1) < order * modulus for u in orbit):
                        continue
                    actual = sum(w * u**2 for w, u in zip(weights, orbit))
                    for q, signed in candidates:
                        assert q**2 * actual == 2 * scale * signed**2
                    count += 1
                    nonrational += bool(actual)
    return count, nonrational


if __name__ == "__main__":
    print("Residue class moment checks per filter family:", test_filters())
    print("Circle progressions and nonzero slopes:", *test_orbits())
