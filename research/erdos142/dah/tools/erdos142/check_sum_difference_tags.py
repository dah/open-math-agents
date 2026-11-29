"""Checks for dense sums with sparse differences and the reverse construction."""

from collections import Counter, defaultdict
from itertools import product
from operator import add, sub
from random import Random


CASES = [
    ((0, 1, 3, 4, 8, 9, 10, 11, 14, 17, 18, 19), add, 4, {-12, 12}, (1, 2)),
    ((0, 1, 2, 4), sub, 1, {7}, (1, 2, 3, 4)),
]


def lifted(c, t):
    q = 2*max(c)+1
    for word in product(c, repeat=t):
        low = sum(x*q**i for i, x in enumerate(word))
        height = sum(x*x for x in word)
        yield low, height


def graph_checks():
    pairs = words = 0
    for c, big, special, missing, powers in CASES:
        m = max(c)
        q = 2*m+1
        other = sub if big is add else add
        digits = range(q) if big is add else range(-m, m+1)
        all_other = range(-m, m+1) if big is add else range(q)
        assert {big(x, y) for x, y in product(c, repeat=2)} == set(digits)
        assert set(all_other)-{other(x, y) for x, y in product(c, repeat=2)} == missing
        for t in powers:
            pts = list(lifted(c, t))
            values = {low+q**t*h for low, h in pts}
            assert len(values) == len(c)**t
            high = defaultdict(set)
            for (x, hx), (y, hy) in product(pts, repeat=2):
                full = x+y+q**t*(hx+hy)
                if full % 2 == 0 and full//2 in values:
                    assert (x, hx) == (y, hy)
                high[big(x, y)].add(big(hx, hy))
                pairs += 1
            for word in product(digits, repeat=t):
                low = sum(d*q**i for i, d in enumerate(word))
                assert len(high[low]) >= 1+word.count(special)
                words += 1
            assert sum(map(len, high.values())) >= q**t+t*q**(t-1)
    return pairs, words


def tag_checks():
    checked = 0
    for d in range(1, 8):
        t = 3**d
        tags = [sum(x*3**i for i, x in enumerate(w)) for w in product((0, 1), repeat=d)]
        for op, digits, repeated in [(add, (0, 1, 2), 1), (sub, (-1, 0, 1), 0)]:
            edges = defaultdict(list)
            for x, y in product(tags, repeat=2):
                edges[op(x, y) % t].append((x, y))
            for w in product(digits, repeat=d):
                residue = sum(x*3**i for i, x in enumerate(w)) % t
                row = edges[residue]
                assert len(row) == 2**w.count(repeated)
                if all(x != y for x, y in row):
                    seen = set()
                    size = 0
                    for x, y in row:
                        if x not in seen and y not in seen:
                            size += 1
                            seen.update((x, y))
                    if op is add:
                        assert 2*size == len(row)
                    else:
                        assert 3*size >= len(row)
                checked += 1
    return checked


def ordinary_lift_checks():
    shifted = 0
    for p, f in [(11, (0, 1, 3)), (17, (0, 1, 3, 6)), (24, (0, 1, 4, 9, 11))]:
        for op in (add, sub):
            large = {op(x, y) % p for x, y in product(f, repeat=2)}
            width = Counter(op(x, y) for x, y in product(range(p), repeat=2))
            count = Counter()
            for a, b in product(range(p), repeat=2):
                hits = {op((a+x)%p, (b+y)%p) for x, y in product(f, repeat=2)}
                count.update(hits)
                shifted += 1
            for z, w in width.items():
                assert count[z] >= len(large)*w
    rng = Random(142)
    for d, p in ((2, 19), (3, 31), (4, 41)):
        f = (0, 1, 3, 4)
        t = 3**d
        tags = [sum(x*3**i for i,x in enumerate(w)) for w in product((0, 1), repeat=d)]
        points = set()
        for s in tags:
            shift = rng.randrange(p)
            points.update(s+t*((shift+x)%p) for x in f)
        assert len(points) == len(tags)*len(f)
        assert all(x == y or x+y not in {2*z for z in points} for x,y in product(points,repeat=2))
    return shifted


if __name__ == "__main__":
    pairs, words = graph_checks()
    print(f"{pairs:,} graph pairs, {words:,} output words, {tag_checks():,} tag fibers, "
          f"{ordinary_lift_checks():,} ordered shift pairs")
