"""Check the prime-power and two-prime tests for rational polynomial lifts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def evaluate(coefficients, x, modulus):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value*x + coefficient) % modulus
    return value


def prime_powers():
    tested = 0
    for p in (3, 5, 7, 11, 13):
        for degree in range(1, min(4, p)):
            for coefficients in product(range(3), repeat=degree):
                if coefficients[-1] == 0:
                    continue
                f = (0, *coefficients)
                derivative = tuple(j*f[j] for j in range(1, len(f)))
                for exponent in range(1, 4):
                    modulus = p**exponent
                    good = [i for i in range(modulus) if evaluate(derivative,i,p)]
                    roots = Counter((i % p, evaluate(f,i,modulus)) for i in good)
                    assert max(roots.values()) == 1
                    fibers = Counter(evaluate(f,i,modulus) for i in good)
                    assert max(fibers.values()) <= degree
                    tested += 1
    return tested


def two_primes():
    tested = 0
    for p,q in combinations((5,7,11,13,17,19,23),2):
        for degree in range(1,4):
            for c in product(range(3),repeat=degree):
                if not c[-1]:
                    continue
                # The two modular polynomials can have unrelated coefficients.
                f = (0,*c)
                g = (1,*c[::-1],1)
                k = p*q-3
                words = [(evaluate(f,i,p), evaluate(g,i,q)) for i in range(k)]
                assert max(Counter(words).values()) <= degree*(degree+1)
                tested += 1
    return tested


def factor(n):
    primes = {}
    for p in range(2,isqrt(n)+1):
        while n % p == 0:
            primes[p] = primes.get(p,0)+1
            n //= p
    if n > 1:
        primes[n] = 1
    return primes


def residues_after_fold():
    tested = 0
    for k in (13, 25, 49, 96):
        cutoff = isqrt(k-1)+1
        for denominator in range(2,5*k):
            pieces = factor(denominator)
            for f in ((0,1),(0,1,1),(0,6,5),(0,5,0,6)):
                degree = len(f)-1
                assert gcd(denominator,*f) == 1
                values = {evaluate(f,i,denominator) for i in range(k)}
                # Check the individual implications even where the combined
                # small-image threshold excludes all examples on a short grid.
                for p,a in pieces.items():
                    if p > k:
                        assert degree*len(values) >= k
                    if 8*degree < p <= k and p**a >= k:
                        assert 4*degree*len(values) >= 3*k
                large = [p for p in pieces if p > cutoff]
                if len(large) >= 2:
                    assert degree**2*len(values) >= k
                removed = 1
                for p,a in pieces.items():
                    if p <= 8*degree or (p <= cutoff and p**a <= k):
                        removed *= p**a
                residual = denominator//removed
                if 8*degree**2*len(values) < k:
                    assert residual == 1 or prime(residual) and residual <= k
                tested += 1
    return tested


def coefficient_gain():
    # The area swept out by the two branches of the improved log coefficient.
    x = Fraction(1,5)
    y = Fraction(1,4)
    gain = x*(x/2)/2 + (y-x)*(x/2)/2
    assert gain == Fraction(1,80)
    assert Fraction(3,8)-gain == Fraction(29,80)
    for n in range(20,501):
        discrete = sum(max(0,min(Fraction(j,2),Fraction(n,2)-2*j))
                       for j in range(n)) / n
        assert abs(discrete-n*gain) <= 1


def nonconstant_prime_cases():
    # Force the remaining denominator to be a genuine large prime, with an
    # initial denominator also containing a small prime and a prime power.
    k = 12011
    tested = 0
    for degree,p,small in ((2,113,4),(3,127,2),(4,113,2)):
        modulus = small*p
        values = {pow(i,degree,modulus) for i in range(k)}
        assert 8*degree**2*len(values) < k and p > isqrt(k-1)+1
        folded = {(small*x % modulus)//small for x in values}
        assert folded == {pow(i,degree,p) for i in range(p)}
        assert p <= degree*len(folded)
        tested += 1
    return tested


if __name__ == '__main__':
    print(f'{prime_powers()} simple-root checks, {two_primes()} two-prime checks')
    print(f'{residues_after_fold()} denominator tests')
    print(f'{nonconstant_prime_cases()} mixed denominators with a surviving large prime')
    coefficient_gain()
    print('Coefficient 29/80 verified with rational arithmetic.')
