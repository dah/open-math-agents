"""Exact checks for small-sumset progression counts and the entropy inequalities."""

from collections import Counter
from itertools import combinations, product
from math import prod


def subsets(a):
    return (s for m in range(1, len(a) + 1) for s in combinations(a, m))


def progressions(a, k, p=None):
    a = set(a)
    result = []
    for x, y in product(a, repeat=2):
        row = tuple(x + i * (y-x) for i in range(k))
        if p is not None:
            row = tuple(t % p for t in row)
        if all(t in a for t in row):
            result.append(row)
    return result


def block_counts():
    count = 0
    for k in (3, 4, 5):
        for x in subsets(tuple(range(9))):
            if len(progressions(x, k)) != len(x):
                continue
            for t in (1, 2, 3, 4):
                full = [2*t*z + i for z in x for i in range(t)]
                ordinary = set(progressions(full, k))
                expected = {tuple(2*t*z + i for i in row)
                            for row in progressions(range(t), k) for z in x}
                assert ordinary == expected
                count += 1
    return count


def affine_counts():
    total = 0
    for p in (11, 17):
        for k in (3, 4, 5):
            for b in [(0, 1, 3, 6, 8), (1, 3, 4, 5, 7, 9), tuple(range(7))]:
                b = set(b)
                rows = {row for row in progressions(b, k, p) if row[0] != row[1]}
                for h in (1, 3, 6, p-1):
                    points = runs = ordered_pairs = 0
                    covered_starts = Counter()
                    for v in range(p):
                        for u in range(1, p):
                            chosen = {(u*i+v) % p for i in range(h)}
                            points += len(chosen & b)
                            for row in rows:
                                ordered_pairs += row[0] in chosen and row[1] in chosen
                                if all(x in chosen for x in row):
                                    runs += 1
                                    covered_starts[row[0]] += 1
                            total += 1
                    assert points == h*(p-1)*len(b)
                    assert runs <= ordered_pairs == len(rows)*h*(h-1)
                    for x in b:
                        assert covered_starts[x] <= sum(row[0] == x for row in rows)*h*(h-1)
    return total


def entropy_counts():
    triples = shells = comparisons = 0
    for a in subsets(tuple(range(9))):
        n = len(a)
        sums = Counter(x+y for x in a for y in a)
        row_products = {x: prod(sums[x+y] for y in a) for x in a}
        pair_product = prod(row_products.values())
        for h in range(n+1):
            assert sum(min(h, r) for r in sums.values()) >= h*(2*n-h)
            shells += 1
        for b in subsets(a):
            s = len({x+y for x in b for y in b})
            least = min(row_products[x] for x in b)
            # Exponentiate the cross-entropy bound and clear all denominators.
            assert s**(n*n) * pair_product * least**(2*n) <= n**(4*n*n)
            comparisons += 1
        for missing in (set(), {min(a)*2}, {max(a)*2}):
            allowed = set(sums) - missing
            if 100*sum(sums[t] for t in missing) > n*n:
                continue
            good = [x for x in a if 10*sum(x+y not in allowed for y in a) <= n]
            for x, y in product(good, repeat=2):
                paths = {(x+i, i+j, j+y) for i, j in product(a, repeat=2)
                         if {x+i, i+j, j+y} <= allowed}
                assert 100*len(paths) >= 79*n*n
                assert all(v-z+w == x+y for v, z, w in paths)
                triples += 1
    # These sets have enough pairs for genuine rejected sums.
    for a in [tuple(range(12)), tuple(range(2, 16)), (0, 1, 2, *range(4, 20))]:
        n = len(a)
        sums = Counter(x+y for x in a for y in a)
        allowed = {s for s in sums if s != min(sums)}
        good = [x for x in a if 10*sum(x+y not in allowed for y in a) <= n]
        assert 100*sum(sums[s] for s in sums.keys()-allowed) <= n*n
        for x, y in product(good, repeat=2):
            paths = sum(x+i in allowed and i+j in allowed and j+y in allowed
                        for i, j in product(a, repeat=2))
            assert 100*paths >= 79*n*n
            triples += 1
    return shells, comparisons, triples


if __name__ == "__main__":
    print(f"{block_counts():,} block constructions and {affine_counts():,} affine samples")
    shells, comparisons, triples = entropy_counts()
    print(f"{shells:,} truncated-sum comparisons, {comparisons:,} entropy inequalities, "
          f"{triples:,} endpoint path counts")
