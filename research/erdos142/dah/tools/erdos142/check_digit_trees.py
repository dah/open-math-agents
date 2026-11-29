"""Check the local rearrangement and the progression exclusion for separated digit trees."""

from collections import Counter
from itertools import product
from math import prod
from random import Random


def sup_product(weighted, modulus=None):
    out = Counter()
    for entries in product(*(a.items() for a in weighted)):
        key = sum(i for i, _ in entries)
        if modulus:
            key %= modulus
        out[key] = max(out[key], prod(v for _, v in entries))
    return sorted(out.values(), reverse=True)


def check_local(weighted, p):
    actual = sup_product(weighted, p*p)
    sorted_weights = [dict(enumerate(sorted(a.values(), reverse=True))) for a in weighted]
    target = sup_product(sorted_weights)
    assert len(actual) >= len(target)
    assert all(x >= y for x, y in zip(actual, target))


def check_weights():
    cases = 0
    all_two = [{i: w for i, w in enumerate(row) if w} for row in product(range(4), repeat=4)
               if 0 < sum(map(bool, row)) <= 2]
    for a, b in product(all_two, repeat=2):
        if any(len({x % 2 for x in z}) == len(z) for z in (a, b)):
            check_local([a, b], 2)
            cases += 1
    rng = Random(142)
    for p in (2, 3, 5):
        for t in range(2, p+2):
            for _ in range(20):
                weights = []
                for i in range(t):
                    size = rng.randint(1, p)
                    if i == 0:
                        digits = rng.sample(range(p*p), size)
                    else:
                        digits = [a+p*rng.randrange(p) for a in rng.sample(range(p), size)]
                    weights.append({a: rng.randrange(1, 10) for a in digits})
                check_local(weights, p)
                cases += 1
    return cases


def sparse_tree(values, p, parent_branches=False):
    if len(values) <= 1:
        return True
    groups = {}
    for x in values:
        v, digit = divmod(x, p)
        groups.setdefault(digit, []).append(v)
    branches = len(groups) > 1
    return not (branches and parent_branches) and all(sparse_tree(g, p, branches) for g in groups.values())


def check_sets():
    count = 0
    for p, size in [(2, 16), (3, 13), (5, 10)]:
        largest = 0
        for mask in range(1, 1 << size):
            a = {x for x in range(size) if mask >> x & 1}
            if sparse_tree(a, p):
                assert all(any(x+j*d not in a for j in range(1, p+1))
                           for x in a for d in range(1, (size-1-x)//p+1))
                count += 1
                largest = max(largest, len(a))
        if p == 2:
            assert largest == 4
    return count


def check_boxes():
    cases = 0
    for p, depth in [(2, 5), (3, 3), (5, 2)]:
        a = {sum(x*p**(2*i) for i, x in enumerate(digits))
             for digits in product(range(p), repeat=depth)}
        assert sparse_tree(a, p)
        sums = {0}
        for t in range(1, p+2):
            sums = {s+x for x in a for s in sums}
            assert len(sums) == (1+t*(p-1))**depth
            cases += 1
    return cases


if __name__ == "__main__":
    print("weighted local comparisons", check_weights())
    print("separated trees exhaustively checked", check_sets())
    print("equality cases", check_boxes())
