"""Integer checks for entropy and support growth under sums of prime-power dilates."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random


def dilate(weights, factor, moduli):
    out = Counter()
    for point, count in weights.items():
        out[tuple(factor * a % q for a, q in zip(point, moduli))] += count
    return out


def add(left, right, moduli):
    out = Counter()
    for x, nx in left.items():
        for y, ny in right.items():
            out[tuple((a + b) % q for a, b, q in zip(x, y, moduli))] += nx * ny
    return out


def layer_powers(weights, p, e, moduli):
    # exp(total weight * conditional entropy) is a rational number.
    values = []
    for _ in range(e + 1):
        values.append(prod(n**n for n in weights.values()))
        weights = dilate(weights, p, moduli)
    return [Fraction(b, a) for a, b in zip(values, values[1:])]


def check_laws(rng, moduli, p, e):
    group = list(product(*(range(q) for q in moduli)))
    inequalities = 0
    for shifts in [(0, 1), (0, 1, 2), (1, 1, 2), (0, e)]:
        for trial in range(12):
            out = Counter({tuple(0 for _ in moduli): 1})
            inputs = []
            for j, shift in enumerate(shifts):
                support = rng.sample(group, rng.randint(1, min(len(group), 4)))
                weights = Counter({x: rng.randint(1, 3) for x in support})
                inputs.append((sum(weights.values()), layer_powers(weights, p, e, moduli)))
                unit = (1, -1, 1 + p, -1 - p)[(trial + j) % 4]
                out = add(out, dilate(weights, unit * p**shift, moduli), moduli)
            size = sum(out.values())
            result = layer_powers(out, p, e, moduli)
            for i, left in enumerate(result):
                for shift, (mass, layers) in zip(shifts, inputs):
                    index = i + shift
                    right = layers[index] if index < e else 1
                    assert size % mass == 0
                    assert left >= right ** (size // mass)
                    inequalities += 1
    return inequalities


def check_transversals(moduli):
    group = list(product(*(range(q) for q in moduli)))
    accepted = 0
    for mask in range(1, 1 << len(group)):
        a = {x for i, x in enumerate(group) if mask >> i & 1}
        weights = Counter(a)
        doubles = dilate(weights, 2, moduli)
        injective = len(doubles) == len(a)
        triples = any(
            tuple((2 * yj - xj) % q for xj, yj, q in zip(x, y, moduli)) in a
            for x in a for y in a if x != y
        )
        assert injective == (not triples)
        if injective:
            accepted += 1
            for sign in (-1, 1):
                assert len(add(doubles, dilate(weights, sign, moduli), moduli)) == len(a)**2
    return accepted


def check_sharpness():
    cases = 0
    for p, e in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (5, 2)]:
        for m in range(1, e):
            for d in (1, 2):
                moduli = (p**e,) * d
                weights = Counter(product(range(p**(e - m)), repeat=d))
                current = weights
                for j in range(1, m + 1):
                    current = add(current, dilate(weights, (-p)**j, moduli), moduli)
                assert len(current) == p**(e*d)
                assert len(set(current.values())) == 1
                cases += 1
    return cases


def check_level_sets():
    cases = 0
    for e in range(2, 12):
        for m in range(1, e):
            for mask in range(1, 1 << (e - m)):
                levels = {m + i for i in range(e - m) if mask >> i & 1}
                cover = {i - j for i in levels for j in range(m + 1)}
                assert min(cover) >= 0 and max(cover) < e
                assert len(cover) >= len(levels) + m
                cases += 1
    return cases


if __name__ == "__main__":
    rng = Random(142)
    groups = [(2, 2, (4, 4)), (2, 3, (8, 4)), (2, 4, (16, 8)),
              (3, 2, (9, 3)), (3, 3, (27,))]
    print("exact entropy comparisons", sum(check_laws(rng, g, p, e) for p, e, g in groups))
    print("exponent-four transversals", sum(check_transversals(g) for g in [(4,), (4, 2), (4, 4)]))
    print("full uniform outputs", check_sharpness())
    print("nonempty level sets", check_level_sets())
