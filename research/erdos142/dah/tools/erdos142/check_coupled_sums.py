"""Finite checks of weighted endpoint expansion and sharp entropy-dual examples."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_sumset_projection import contains_progression, subsets


def potential(points, roots):
    envelope = Counter()
    for x, u in zip(points, roots):
        for y, v in zip(points, roots):
            envelope[x+y] = max(envelope[x+y], u*v)
    return envelope


def finite_expansion():
    rng = Random(142)
    tests = exact_layers = 0
    for k in (3, 4, 5):
        hosts = [a for a in subsets(range(11)) if not contains_progression(a, k)]
        minimum = {n: min(max(a)-min(a)+1 for a in hosts if len(a) == n)
                   for n in set(map(len, hosts))}
        for a in hosts:
            n = len(a)
            for roots in ([1]*n, [(x % 3)+1 for x in a], rng.choices(range(1, 7), k=n)):
                envelope = potential(a, roots)
                levels = sorted({0, *(w*w for w in roots)})
                integrated = 0
                for l, u in zip(levels, levels[1:]):
                    z = [x for x, v in zip(a, roots) if v*v >= u]
                    sums = {x+y for x in z for y in z}
                    assert all(envelope[s] >= u for s in sums)
                    assert 36*n*n*len(sums) >= minimum[n]*len(z)**2
                    integrated += (u-l)*len(sums)
                    exact_layers += 1
                rank_sum = sum((2*j+1)*v*v for j,v in enumerate(sorted(roots, reverse=True)))
                assert sum(envelope.values()) >= integrated
                assert 36*n*n*integrated >= minimum[n]*rank_sum
                assert rank_sum**n >= n**n*prod(2*j+1 for j in range(n))*prod(v*v for v in roots)
                tests += 1
    return tests, exact_layers


def equality_examples():
    # Coordinate output weights are 1, t and t^2. Split the middle weight
    # equally between its two representations to make the marginals equal.
    count = 0
    for d in (1, 2, 3):
        for ts in product((F(1, 3), F(1), F(5, 2)), repeat=d):
            digits = list(product((0, 1), repeat=d))
            points = [sum(v*3**i for i,v in enumerate(x)) for x in digits]
            roots = [prod(t**v for t,v in zip(ts,x)) for x in digits]
            env = potential(points, roots)
            total = sum(env.values())
            sums = Counter()
            marginals = Counter()
            for x, a in zip(digits, points):
                for y, b in zip(digits, points):
                    weight = prod(t**(u+v)/(2 if u != v else 1) for t,u,v in zip(ts,x,y))
                    sums[a+b] += weight/total
                    marginals[a] += weight/total
            assert sums == {s: v/total for s,v in env.items()}
            for x, a in zip(digits, points):
                expected = prod(((1+t/2) if v == 0 else (t*t+t/2))/(1+t+t*t) for v,t in zip(x,ts))
                assert marginals[a] == expected
            count += 1
    a = (0, 1, 3, 4, 20)
    assert not contains_progression(a, 3)
    s = {x+y for x in a for y in a}
    required = sum(min((x == 20)+(y == 20) for x in a for y in a if x+y == z) for z in s)
    assert F(required, len(s)) == F(3,7) > F(2,len(a))
    return count


if __name__ == "__main__":
    print("weighted support checks and thresholds", finite_expansion())
    print("rational primal and dual equalities", equality_examples())
