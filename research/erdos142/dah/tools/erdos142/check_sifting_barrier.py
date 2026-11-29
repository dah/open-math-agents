"""Exact Fourier checks for the prime cyclic Riesz product used in the sifting example."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def convolve(a, b):
    out = defaultdict(F)
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] += x*y
    return dict(out)


def fourier_product(n, base, site):
    coeffs = {0: F(1)}
    for i in range(n):
        coeffs = convolve(coeffs, {base**i*k: v for k, v in site.items()})
    return coeffs


def check(n, base, prime, slope):
    assert prime > 2*base**n and base > 12
    neg = {0: F(1), 1: slope, -1: slope, 2: -slope, -2: -slope}
    pos = {k: abs(v) for k, v in neg.items()}
    one_site = {0: F(1), **{k: slope**2 for k in (-2, -1, 1, 2)}}
    spectrum = fourier_product(n, base, one_site)
    tests = 0
    for sign, coeffs in ((-1, neg), (1, pos)):
        direct = fourier_product(n, base, coeffs)
        cyclic = {k % prime: v for k, v in direct.items()}
        assert len(cyclic) == 5**n
        assert {k % prime: v for k, v in spectrum.items()} == {k: v*v for k,v in cyclic.items()}
        triple = sum(x*x*cyclic.get((-2*k) % prime, 0) for k,x in cyclic.items())
        assert triple == (1+2*sign*slope**3)**n
        assert sum(v*v for v in cyclic.values()) == (1+4*slope**2)**n
        tests += len(cyclic)

    if n <= 2:
        direct, single = {0: F(1)}, {0: F(1)}
        for order in range(1, 6):
            direct = convolve(direct, spectrum)
            single = convolve(single, one_site)
            cyclic_constant = sum(v for k,v in direct.items() if k % prime == 0)
            assert cyclic_constant == single[0]**n
    return tests


def label_bound(base, dimension, prime):
    counts = defaultdict(int)
    for x in range(prime):
        phases = tuple((base*((base**i*x) % prime))//prime for i in range(dimension))
        cell = (base**dimension*x)//prime
        digits = tuple(cell//base**i % base for i in reversed(range(dimension)))
        assert phases == digits
        counts[phases] += 1
    small, rem = divmod(prime, base**dimension)
    assert sum(v == small+1 for v in counts.values()) == rem
    assert all(counts[cell] in (small,small+1) for cell in product(range(base),repeat=dimension))


if __name__ == '__main__':
    for n, base, p in ((1, 17, 37), (2, 17, 587), (3, 17, 9833), (4, 17, 167047)):
        assert all(p % i for i in range(2, int(p**0.5)+1))
        print(f'{n} factors, modulus {p}, verified Fourier coefficients {check(n,base,p,F(1,11))}')
        if n <= 3:
            label_bound(base,n,p)
