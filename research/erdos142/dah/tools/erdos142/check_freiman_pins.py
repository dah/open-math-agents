"""Check higher-order pin isolation, difference models and translated covers."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import lcm
from random import Random

from check_abelian_compression import candidate_subsets, cap, points, row_maps


def add(moduli, terms):
    return tuple(sum(column) % m for m, column in zip(moduli, zip(*terms)))


def diff(moduli, x, y):
    return tuple((a - b) % m for m, a, b in zip(moduli, x, y))


def sums(moduli, subset, h):
    return {add(moduli, terms) for terms in combinations_with_replacement(subset, h)}


def relations(moduli, mapping, destination, h):
    # Equality/reflection of every pair of h-sums is exactly bijectivity
    # of this map between the two sets of sums, including repetitions.
    forward, back = {}, {}
    for terms in combinations_with_replacement(mapping, h):
        origin = add(moduli, terms)
        images = tuple(mapping[x] for x in terms)
        target = add(destination, images) if destination else sum(images)
        assert forward.setdefault(origin, target) == target
        assert back.setdefault(target, origin) == origin
    return len(forward)


def cover(moduli, original, model, h, stats):
    if not model:
        return
    difference = {}
    for x, y in product(model, repeat=2):
        d = diff(moduli, x, y)
        value = model[x] - model[y]
        assert difference.setdefault(d, value) == value
    assert len(set(difference.values())) == len(difference)
    stats['difference-set sum values'] += relations(moduli, difference, None, h)
    chosen, occupied = [], set()
    for a in sorted(original):
        shift = {add(moduli, (a, b)) for b in model}
        if not (occupied & shift):
            chosen.append(a)
            occupied.update(shift)
    assert len(occupied) == len(chosen) * len(model) <= len(sums(moduli, original, 2))
    assert all(any(diff(moduli, x, a) in difference for a in chosen) for x in original)
    stats['translated covers'] += 1


def check_group(moduli, rng, stats):
    rows, m = row_maps(moduli), lcm(*moduli)
    for original in candidate_subsets(moduli, rng, 7):
        if not cap(moduli, original):
            continue
        for k in (2, 3, 4):
            positive, negative = (sums(moduli, original, h) for h in (k, k-1))
            candidates = {diff(moduli, x, y) for x in positive for y in negative}
            for row in rows:
                multiplicity = Counter(row[t] for t in candidates)
                pins = {a: row[a] for a in original if multiplicity[row[a]] == 1}
                assert len(pins) == len(set(pins.values()))
                stats['projected sum values'] += relations(moduli, pins, (m,), k)
                stats['set-map-order cases'] += 1
                if pins and k == 4:
                    width = (m + k - 1) // k
                    for shift in range(m):
                        model = {a: (v[0] - shift) % m for a, v in pins.items()
                                 if (v[0] - shift) % m < width}
                        relations(moduli, model, None, k)
                        cover(moduli, original, model, 2, stats)


def main():
    rng, stats = Random(142), Counter()
    for moduli in ((2, 4), (3, 3), (3, 6), (4, 9)):
        check_group(moduli, rng, stats)
    # Sparse sources with a genuine additive relation and a change of representatives.
    for p in (107, 149, 211):
        moduli = (p,)
        base = {((p - 7 + i) % p,): i for i in (0, 1, 5, 6, 17)}
        assert cap(moduli, set(base))
        for h in (2, 3):
            assert relations(moduli, base, None, 2 * h)
            cover(moduli, set(base), base, h, stats)
    # At modulus 101 the same representatives fail to reflect six-term sums.
    assert 6 * 17 != 1 and (6 * 17 - 1) % 101 == 0
    for key, value in stats.items():
        print(f'{key}: {value:,}')


if __name__ == '__main__':
    main()
