"""Verify linear circle charts on every real start/step and sharp two-chart budgets."""

from fractions import Fraction
from itertools import accumulate, combinations
from math import log, prod


# The intervals in chart i are (i*scale+after[i], (i+1)*scale-before[i+1]).
# A zero endpoint gap still omits its seam.
PROFILES = [
    (3, 2, [0, 0], [1, 1]),
    (4, 2, [0, 0], [1, 1]),
    (5, 6, [0, 0], [3, 2]),
    (6, 15, [3, 0], [5, 4]),
    (7, 14, [2, 0], [5, 3]),
    (8, 24, [4, 0], [8, 5]),
    (9, 6, [1, 0], [2, 1]),
    (12, 24, [9, 2, 5, 2, 5, 2], [7, 2, 3, 1, 7, 1]),
    (14, 24, [8, 0, 4, 4, 5, 0], [8, 8, 0, 1, 2, 4]),
    (15, 24, [8, 0, 6, 4, 5, 0], [7, 6, 0, 0, 2, 5]),
    (16, 24, [9, 0, 0, 3, 6, 4], [6, 8, 3, 2, 1, 0]),
]


def check_profile(k, scale, after, before):
    charts = len(after)
    period = charts * scale
    arcs = [(i*scale + after[i], (i+1)*scale - before[(i+1) % charts])
            for i in range(charts)]
    assert all(l < r for l, r in arcs)
    endpoints = {v % period for pair in arcs for v in pair} | {0}
    offsets = {(v - u) % period for u in endpoints for v in endpoints}
    critical = {Fraction(0), Fraction(period, 2)}
    for d in range(1, k):
        for shift in offsets:
            for num in range(shift, d * period // 2 + 1, period):
                critical.add(Fraction(num, d))

    tested = surviving = 0
    ordered = sorted(critical)
    for left, right in zip(ordered, ordered[1:]):
        # The mediant lies strictly between the two consecutive critical steps.
        p, q = left.numerator + right.numerator, left.denominator + right.denominator
        size = period*q
        events = {0: 0, size: 0}
        active = 0
        for j in range(k):
            for l, r in arcs:
                a, b = (q*l-j*p) % size, (q*r-j*p) % size
                active += a > b
                events[a] = events.get(a, 0) + 1
                events[b] = events.get(b, 0) - 1
        cuts = sorted(events)
        for a, b in zip(cuts, cuts[1:]):
            active += events[a]
            tested += 1
            if active == k:
                word = [(a+b+2*j*p) // (2*q*scale) for j in range(k)]
                assert all(x+z == 2*y for x, y, z in zip(word, word[1:], word[2:]))
                surviving += 1
    measure = Fraction(sum(r-l for l, r in arcs), period)
    return measure, len(ordered)-1, tested, surviving


def check_chart_words(k, scale, after, before):
    """Eliminate the start by interval intersections for each feasible chart word."""
    charts = len(after)

    def interval(index):
        return (index*scale + after[index % charts],
                (index+1)*scale - before[(index+1) % charts])

    def visit(chart, step_floor, word, bounds, low, high):
        j = len(word)
        if j == k:
            assert all(x+z == 2*y for x, y, z in zip(word, word[1:], word[2:]))
            return 1
        count = 0
        for current in (chart+step_floor, chart+step_floor+1):
            a, b = interval(current)
            left, right = low, high
            for i, (l, r) in enumerate(bounds):
                left = max(left, Fraction(a-r, j-i))
                right = min(right, Fraction(b-l, j-i))
                if left >= right:
                    break
            else:
                count += visit(current, step_floor, word+[current], bounds+[(a,b)], left, right)
        return count

    return sum(visit(first, step, [first], [interval(first)], Fraction(step*scale),
                     min(Fraction((step+1)*scale), Fraction(charts*scale, 2)))
               for first in range(charts) for step in range((charts+1)//2))


# Each pair gives the starting chart parity and successive chart increments.
COVERS = {
    3: [(0, '10')],
    4: [(0, '010'), (1, '011'), (1, '001'), (0, '101')],
    5: [(0, '0100'), (0, '1011'), (0, '1010'), (1, '0001'), (0, '0010')],
    6: [(0, '10110'), (0, '00100'), (0, '10101'), (1, '00001'), (0, '01101'), (0, '01000')],
    7: [(0, '101101'), (0, '000100'), (0, '010101'), (0, '111110'), (0, '001000')],
    8: [(0, '1011011'), (0, '0001000'), (0, '0101010'), (0, '0110110'), (1, '0000001')],
}


def word_halfplanes(first, increments, budget):
    """Closed halfplanes for feasibility of this word at A+B+C=budget."""
    assert set(increments) == {'0', '1'}
    word = list(accumulate(map(int, increments), initial=first))
    lower = [(0, (0, 0, 0), 1)]
    upper = [(1, (0, 0, 0), 1)]
    for i, j in combinations(range(len(word)), 2):
            # Coefficients of the right-even, left-even and left-odd gaps.
        def gaps(right_chart, preceding_chart):
            return (int(right_chart % 2 == 0),
                    int(preceding_chart % 2 == 1), int(preceding_chart % 2 == 0))
        lower.append((word[j]-word[i]-1, gaps(word[j], word[i]), j-i))
        upper.append((word[j]-word[i]+1, gaps(word[i], word[j]), j-i))
    rows = set()
    for lo, a, d in lower:
        for hi, b, e in upper:
            h = hi*d - lo*e
            assert h > 0  # all these words are strictly feasible at zero gaps
            u, v, w = [e*x+d*y for x, y in zip(a, b)]
            if max(u, v, w)*budget <= h:
                continue
            # u*A + v*B + w*(budget-A-B) <= h
            rows.add((u-w, v-w, w*budget-h))
    return sorted(rows)


def clip(vertices, form):
    if not vertices:
        return []
    a, b, c = form
    out = []
    p = vertices[-1]
    u = a*p[0]+b*p[1]+c
    for q in vertices:
        v = a*q[0]+b*q[1]+c
        if u*v < 0:
            t = u/(u-v)
            out.append((p[0]+t*(q[0]-p[0]), p[1]+t*(q[1]-p[1])))
        if v <= 0:
            out.append(q)
        p, u = q, v
    return out


def area2(poly):
    return abs(sum(x*b-y*a for (x, y), (a, b) in zip(poly, poly[1:] + poly[:1])))


def subtract(poly, halfplanes):
    outside = []
    for row in halfplanes:
        piece = clip(poly, tuple(-a for a in row))
        if area2(piece):
            outside.append(piece)
        poly = clip(poly, row)
        if not area2(poly):
            break
    return outside


def check_cover(k, budget):
    origin = Fraction(0)
    uncovered = [[(origin, origin), (budget, origin), (origin, budget)]]
    for first, steps in COVERS[k]:
        assert len(steps) == k-1
        region = word_halfplanes(first, steps, budget)
        uncovered = [rest for poly in uncovered for rest in subtract(poly, region)]
    assert not uncovered


if __name__ == '__main__':
    for k, scale, after, before in PROFILES:
        measure, steps, cells, surviving = check_profile(k, scale, after, before)
        chart_words = check_chart_words(k, scale, after, before)
        if k in COVERS:
            check_cover(k, 2*(1-measure))
        print(f'k={k}, charts={len(after)}, measure={measure}, '
              f'step intervals={steps}, start cells={cells}, surviving cells={surviving}, '
              f'feasible chart words across step ranges={chart_words}', flush=True)
        if k >= 5:
            inner = {5: [4], 6: [4], 7: [4], 8: [3], 9: [72/19, 16],
                     12: [48/13, 16], 14: [24/7, 10], 15: [24/7, 10],
                     16: [3, 11]}[k]
            costs = [log(1/measure), *map(log, inner)]
            n = len(costs) + 1
            print(f'  C_{k} = {n*(2**(n-1)*prod(costs))**(1/n):.10f}')
