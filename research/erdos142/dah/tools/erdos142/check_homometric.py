"""Check equal difference counts, the least small diameter and the moment-curve family."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import isqrt


SMALL = (0, 1, 4, 5, 11, 13)
TWIN = (0, 1, 2, 6, 10, 13)
MAXIMUM = (0, 1, 3, 12, 13, 15, 19, 20, 22)
MAXIMUM_TWIN = (0, 1, 3, 7, 8, 10, 19, 20, 22)


def differences(points):
    return Counter(x-y for x in points for y in points)


def progressions(points):
    s = set(points)
    return [(x,y,2*y-x) for x in s for y in s if x < y and 2*y-x in s]


def first_diameter():
    for d in range(1, 14):
        previous = {}
        discrepancies = set()
        for inside in range(1 << (d-1)):
            mask = 1 | (inside << 1) | (1 << d)
            counts = tuple((mask & (mask >> h)).bit_count() for h in range(d+1))
            has_ap = any(mask & (mask >> h) & (mask >> (2*h)) for h in range(1,d//2+1))
            if counts in previous and previous[counts] != has_ap:
                discrepancies.add(counts)
            previous[counts] = has_ap
        if discrepancies:
            assert len(discrepancies) == 1
            return d
    raise AssertionError('no example found')


def family(target):
    values = tuple(sorted(set(target)))
    assert values and values[0] == 0
    k = len(values)
    prime = max(5,k)
    while any(prime % d == 0 for d in range(2,isqrt(prime)+1)):
        prime += 1
    base = 4*prime
    tags = [sum((i**j % prime)*base**(j-1) for j in range(1,5)) for i in range(k)]
    sums = [sum(s) for s in combinations_with_replacement(tags,4)]
    assert len(set(sums)) == len(sums)
    step = 2*values[-1]+1
    u = [step*t+x for t,x in zip(tags,values)]
    v = [step*t for t in tags]
    a = {x+y for x in u for y in v}
    b = {x-y for x in u for y in v}
    assert len(a) == len(b) == k*k
    assert set(values) <= b
    assert not progressions(a) and differences(a) == differences(b)
    return a, b


if __name__ == '__main__':
    assert differences(SMALL) == differences(TWIN)
    assert not progressions(SMALL) and sorted(progressions(TWIN)) == [(0,1,2),(2,6,10)]
    assert all((x+z-2*y) % 19 or x == y == z for x,y,z in product(SMALL,repeat=3))
    print(f'least integer diameter = {first_diameter()}')
    assert not progressions(MAXIMUM) and differences(MAXIMUM) == differences(MAXIMUM_TWIN)
    assert sorted(progressions(MAXIMUM_TWIN)) == [(0,10,20),(1,10,19)]
    # Enumerate all 10-point masks, using Gosper's recurrence. Every larger set contains one.
    mask = (1 << 10)-1
    inspected = 0
    while mask < (1 << 23):
        assert any(mask & (mask >> h) & (mask >> (2*h)) for h in range(1,12))
        inspected += 1
        low = mask & -mask
        moved = mask + low
        mask = moved | (((moved ^ mask) >> 2)//low)
    from math import comb
    assert inspected == comb(23,10)
    print(f'r3(23) = 9 after checking all {inspected} ten-point subsets')
    for k in range(3,17):
        a,b = family(range(k))
        print(f'interval length {k}, points {len(a)}, diameter at most {max(max(a)-min(a),max(b)-min(b))}')
    family([0,1,4,11,14,23])
    # All signed differences in a two-digit example, independently of factorization.
    ac = {19*x+y for x,y in product(SMALL,repeat=2)}
    bc = {19*x+y for x,y in product(TWIN,repeat=2)}
    assert not progressions(ac) and differences(ac) == differences(bc)
