"""Finite checks for progressions with a common difference prime to p."""

from itertools import combinations
from math import gcd, lcm


def supports(n, p, k, cyclic=False):
    result = set()
    limit = n-1 if cyclic else (n-1)//(k-1)
    for d in range(1, limit+1):
        if d % p:
            for a in range(n if cyclic else n-(k-1)*d):
                sites = {(a+j*d) % n for j in range(k)}
                result.add(sum(1 << i for i in sites))
    return result


def cyclic_tests():
    count = 0
    for p, power in ((2, 2), (2, 4), (2, 8), (3, 3), (3, 9), (5, 5)):
        for n in range(power, 19, power):
            edges = supports(n, p, power+1, True)
            bound = n-n//power
            # Every set of size one above the bound contains a forbidden progression.
            for indices in combinations(range(n), bound+1):
                mask = sum(1 << i for i in indices)
                assert any(edge & mask == edge for edge in edges)
                count += 1
            periodic = sum(1 << i for i in range(n) if i % power)
            assert periodic.bit_count() == bound and all(edge & periodic != edge for edge in edges)
    return count


def interval_tests():
    checks = 0
    for n, p, power in ((12, 2, 2), (12, 2, 4), (11, 3, 3), (11, 5, 5)):
        offsets = [-1, *range(1, power)]
        mod = p*lcm(*map(abs, offsets))
        stride = mod//power
        assert gcd(stride, p) == 1 and all(mod % (p*abs(j)) == 0 for j in offsets)
        edges = supports(n, p, power+1)
        width, step_bound = 5, 7
        steps = [d for d in range(1, step_bound+1) if d % p]
        for mask in range(1 << n):
            if any(edge & mask == edge for edge in edges):
                continue
            def member(i):
                return 0 <= i < n and (mask >> i) & 1
            bad = rows = missed = lost = 0
            for root in range(n):
                row = [j for j in range(width) if member(root+stride*j)]
                pins = [stride*j for j in row if j % power == 0]
                rows += len(row)
                if not pins:
                    bad += 1
                    assert power*len(row) <= (power-1)*width
                pin = pins[0] if pins else 0
                for j in offsets:
                    anchored = sum(not member(root+pin+j*d) for d in steps)
                    ordinary = sum(not member(root+j*d) for d in steps)
                    # Shifting by pin/j preserves all step residues modulo p.
                    assert abs(anchored-ordinary) <= abs(pin//j)
                    missed += anchored
                    lost += ordinary
            assert rows >= width*mask.bit_count()-stride*width**2
            assert (n-bad)*len(steps) <= missed <= lost+n*power*stride*width
            checks += 1
    return checks


def sharp_size(n, p, power):
    q, r = divmod(n, power)
    holes = q
    if r == 0 or (r == 1 and q and q % p == 0):
        holes -= 1
    return n-holes


def exact_intervals():
    count = 0
    for p, power in ((2, 2), (3, 3), (5, 5), (7, 7), (3, 9)):
        for n in range(1, 23):
            edges = supports(n, p, power+1)
            expected = sharp_size(n, p, power)
            q, r = divmod(n, power)
            if r == 0:
                omitted = set(range(power, n, power))
            elif r == 1 and q and q % p == 0:
                omitted = set(range(power, n-1, power))
            else:
                omitted = set(range(r, n, power))
            witness = sum(1 << i for i in range(n) if i not in omitted)
            assert witness.bit_count() == expected and all(e & witness != e for e in edges)
            for deleted in combinations(range(n), n-expected-1) if expected < n else ():
                mask = (1 << n)-1-sum(1 << i for i in deleted)
                assert any(e & mask == e for e in edges)
                count += 1
    return count


if __name__ == '__main__':
    print('interval obstructions at one over the exact size', exact_intervals())
    print('cyclic obstructions at one over the sharp size', cyclic_tests())
    print('finite interval masks with the pin and boundary inequalities', interval_tests())
