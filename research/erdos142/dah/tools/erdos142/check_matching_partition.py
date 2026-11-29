"""Exact checks for the weighted matching bound and Bohr-set volume inequality."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod


def matchings(edges):
    result = []
    for size in range(len(edges) + 1):
        for selection in combinations(range(len(edges)), size):
            chosen = [edges[i] for i in selection]
            if sum(map(len, chosen)) == len(set().union(*chosen)):
                result.append(selection)
    return result


def check_random_edges(n, edges, vertex_weight):
    # Each vertex independently has probability 1/2 of being absent. The
    # occupied alternatives each have probability 1/4 and distinct masses.
    family = matchings(edges)
    total_probability = 4**n
    individual = [0] * len(edges)
    direct_matching = 0
    direct_maximum = 0
    for state in product(range(3), repeat=n):
        probability = 2**state.count(0)
        occupied = [i for i, edge in enumerate(edges) if all(state[v] for v in edge)]
        weights = [0] * len(edges)
        for i in occupied:
            weights[i] = sum(vertex_weight[v] * state[v] for v in edges[i])
            individual[i] += probability * weights[i]
        deleted = set().union(*(edges[i] for i in occupied))
        loss = sum(vertex_weight[v] * state[v] for v in deleted)
        assert loss <= sum(weights)
        colors = []
        for i in occupied:
            for used in colors:
                if used.isdisjoint(edges[i]):
                    used.update(edges[i])
                    break
            else:
                colors.append(set(edges[i]))
        assert loss <= len(colors) * max(sum(weights[i] for i in m) for m in family)
        expansion = sum(prod(weights[i] for i in m) for m in family)
        maximum = max(prod(1 + weights[i] for i in m) for m in family)
        assert maximum <= expansion
        direct_matching += probability * expansion
        direct_maximum += probability * maximum
    means = [Fraction(w, total_probability) for w in individual]
    by_independence = sum(prod(means[i] for i in m) for m in family)
    assert Fraction(direct_matching, total_probability) == by_independence
    assert Fraction(direct_maximum, total_probability) <= prod(1 + x for x in means)
    return 3**n, len(family)


def bohr_tests():
    checked = 0
    for p in (17, 31, 47):
        conditions = list(product(range(1, 7), range(1, 6)))
        masks = {(a, r): {x for x in range(p) if min((a*x) % p, (-a*x) % p) <= r}
                 for a, r in conditions}
        for rank in range(1, 4):
            for params in combinations_with_replacement(conditions, rank):
                bohr = set.intersection(*(masks[v] for v in params))
                boxes = prod((p+r-1)//r for _, r in params)
                assert len(bohr)*boxes >= p
                checked += 1
    return checked


if __name__ == "__main__":
    cases = [(6, [{0, 1}, {2, 3}, {2, 5}, {0, 2, 4}, {1, 3, 4}, {1, 4, 5}]),
             (7, [{0, 3}, {2, 6}, {3, 5}, {0, 2, 4}, {1, 3, 6}, {2, 3, 5},
                  {3, 4, 6}, {0, 1, 2, 5}, {1, 2, 4, 6}])]
    total = 0
    for n, edges in cases:
        for weights in ([1]*n, list(range(n)), [i % 3 for i in range(n)]):
            outcomes, count = check_random_edges(n, edges, weights)
            total += outcomes
            print("vertices, edges, matchings, outcomes", n, len(edges), count, outcomes)
    print("weighted outcomes", total)
    print("Bohr volume bounds", bohr_tests())
