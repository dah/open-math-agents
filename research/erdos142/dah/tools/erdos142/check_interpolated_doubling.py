"""Integer dual certificates on rational interpolation grids."""

import json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path


def check(data):
    n, k, denominator = data['grid'], data['k'], data['denominator']
    factor = F(data['factor'])
    total = Counter()
    for weight, operation, *args in data['rows']:
        assert weight > 0
        if operation == 'm':
            (i,) = args
            terms = [(i, 1), (i-1, -1)]
        elif operation == 's':
            i, j = args
            terms = [(i, 1), (j, 1), (i+j, -1)]
        elif operation == 'g':
            i, j, u = args
            v = k-1-u
            assert u > 0 and v > 0
            gap = max((i+u-1)//u, (j+v-1)//v)
            terms = [(i+j+gap, 1), (i, -1), (j, -1)]
        else:
            assert operation == 'p'
            i, prime, power = args
            assert 2 <= prime <= power <= k
            assert all(prime % a for a in range(2, prime))
            quotient = power
            while quotient % prime == 0:
                quotient //= prime
            assert quotient == 1
            terms = [(prime*i, power), (i, -prime*(power-1))]
        for position, coefficient in terms:
            assert position >= 0
            total[position] += weight*coefficient
    assert {i: c for i, c in total.items() if c} == {n: -denominator*factor, 2*n: denominator}
    return len(data['rows'])


def interpolation():
    """Count every shifted grid explicitly, including fractional block endpoints."""
    checked = 0
    for modulus in range(1, 13):
        for x in range(1, 2*modulus+1):
            for y in range(1, x+1):
                for u in range(1, 5):
                    for v in range(1, 5):
                        gap = max((x+u-1)//u, (y+v-1)//v)
                        terminal = x+gap+y
                        seen = [Counter() for _ in range(3)]
                        for shift in range(modulus):
                            size = (terminal+shift)//modulus
                            a = (x+shift)//modulus
                            middle = (x+gap+shift)//modulus-a
                            b = size-a-middle
                            assert a <= u*(middle+1) and b <= v*(middle+1)
                            for counts, width in zip(seen, [a, b, size]):
                                counts[width] += 1
                        for width, counts in zip([x,y,terminal],seen):
                            low, r = divmod(width, modulus)
                            assert counts[low] == modulus-r and counts[low+1] == r
                        checked += 1
    return checked


if __name__ == '__main__':
    for cert in json.loads(Path(__file__).with_name('doubling-inequalities.json').read_text()):
        print(f"k={cert['k']}, factor {cert['factor']}, {check(cert)} exact inequalities")
    print('shifted-grid comparisons', interpolation())
