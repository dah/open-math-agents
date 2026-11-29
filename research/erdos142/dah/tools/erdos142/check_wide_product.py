"""Verify the eight-dimensional three-term construction using exact rational arithmetic."""

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


V = F(21, 17)
FIRST = (F(1, 9), F(5, 9))
OTHER = (F(3, 26), F(8, 13))
COST = F(10, 9)
CUTOFF = F(12, 7)
ETA = F(1, 10**8)
RATIO = F(11)
GROWTH = F(101, 100)
HALF = F(1, 2)


@dataclass(frozen=True)
class Line:
    slope: F
    intercept: F

    def __call__(self, x):
        return self.slope*x + self.intercept


@dataclass(frozen=True)
class Segment:
    left: F
    right: F
    line: Line


def slices(domain, upper, lower):
    """Widths between the lower and upper envelopes of affine inequalities."""
    left, right = domain
    knots = {left, right}
    for a, b in combinations(upper + lower, 2):
        if a.slope != b.slope:
            point = (b.intercept-a.intercept)/(a.slope-b.slope)
            if left < point < right:
                knots.add(point)
    result = []
    ordered = sorted(knots)
    for x, y in zip(ordered, ordered[1:]):
        mid = (x+y)/2
        top = min(upper, key=lambda line: line(mid))
        bottom = max(lower, key=lambda line: line(mid))
        if top(mid) <= bottom(mid):
            continue
        line = Line(top.slope-bottom.slope, top.intercept-bottom.intercept)
        if result and result[-1].right == x and result[-1].line == line:
            result[-1] = Segment(result[-1].left, y, line)
        else:
            result.append(Segment(x, y, line))
    return result


def marker_bounds(sheet, v=V):
    upper = [Line(F(0), F(1, 4)), Line(v/2, F(0)), Line(-v/2, v/2)]
    lower = [Line(-l.slope, -l.intercept) for l in upper]
    if sheet:
        beta = RATIO/(1+RATIO)
        lower.append(Line(v*(HALF-beta), F(0)))
        upper.append(Line(v/2, -v*ETA))
        if sheet == 'upper':
            beta_upper = GROWTH*RATIO/(2+GROWTH*RATIO)
            upper.append(Line(v*(HALF-beta_upper), F(0)))
    return upper, lower


def marker(domain, sheet=None):
    upper, lower = marker_bounds(sheet)
    return slices(domain, upper, lower)


def ordinary(cap, v=V):
    zero = Line(F(0), F(0))
    high = slices((F(0), F(1, 3)),
                  [Line(F(0), HALF), Line(2*v, F(0)), Line(-2*v, v)], [zero])
    low = slices((F(1, 3), cap), [Line(F(0), HALF), Line(-v, HALF+v/2)], [zero])
    return high + low


def scale(segments, cost):
    return [Segment(cost*s.left, cost*s.right,
                    Line(s.line.slope/cost**2, s.line.intercept/cost)) for s in segments]


def integrate_jumps(profiles, cutoff):
    """Convolve jumps in the value and slope, then integrate their truncated powers."""
    terms = {(F(0), 0): F(1)}
    for profile in profiles:
        jumps = {}
        for segment in profile:
            for point, sign in ((segment.left, 1), (segment.right, -1)):
                for degree, value in ((0, segment.line(point)), (1, segment.line.slope)):
                    key = point, degree
                    jumps[key] = jumps.get(key, 0) + sign*value
        next_terms = {}
        for (start, degree), coeff in terms.items():
            for (point, power), jump in jumps.items():
                total = start+point
                if total < cutoff and jump:
                    key = total, degree+power+1
                    next_terms[key] = next_terms.get(key, 0) + coeff*jump
        terms = next_terms
    return sum(coeff*(cutoff-start)**degree/factorial(degree)
               for (start, degree), coeff in terms.items())


def integrate_boxes(profiles, cutoff):
    """Integrate the affine product on each box by upper-face inclusion-exclusion."""
    dimension = len(profiles)
    answer = F(0)
    for box in product(*profiles):
        for choices in product((0, 1), repeat=dimension):
            edges = [s.right if upper else s.left for s, upper in zip(box, choices)]
            radius = cutoff-sum(edges)
            if radius <= 0:
                continue
            coefficients = [F(1)]
            for segment, edge in zip(box, edges):
                affine = segment.line
                new = [F(0)]*(len(coefficients)+1)
                for i, c in enumerate(coefficients):
                    new[i] += c*affine(edge)
                    new[i+1] += c*affine.slope
                coefficients = new
            value = sum(c*radius**(dimension+i)/factorial(dimension+i)
                        for i, c in enumerate(coefficients))
            answer += (-1)**sum(choices)*value
    return answer


def decimal(fraction):
    return Decimal(fraction.numerator)/Decimal(fraction.denominator)


def main():
    assert GROWTH**100 > F(5, 2)
    assert OTHER[1]-OTHER[0] == HALF
    assert F(1, 3)-FIRST[1]+FIRST[0]/2 == -F(1, 6)
    assert F(1, 3)-FIRST[0]+FIRST[1]/2 == HALF
    measure = []
    for label in ('lower', 'upper', 'deletion'):
        if label == 'deletion':
            profiles = [scale(ordinary(FIRST[1]), COST)] + [ordinary(OTHER[1])]*3
            cutoff = CUTOFF/2
        else:
            profiles = [scale(marker(FIRST, label), COST)] + [marker(OTHER)]*3
            cutoff = CUTOFF
        jumps = integrate_jumps(profiles, cutoff)
        boxes = integrate_boxes(profiles, cutoff)
        assert jumps == boxes > 0
        measure.append(jumps)
        print(f'{label} integral = {jumps}')
    a = HALF-V/12-1/(8*V)
    lower, upper, deleted = measure
    volume = a**4 + (lower+upper)/4-deleted
    assert F('0.29658747328')**4 < volume < F('0.29658747329')**4
    with localcontext() as ctx:
        ctx.prec = 55
        area = decimal(volume).sqrt().sqrt()
        coefficient = 2*(-area.ln()).sqrt()
        print(f'base area = {a}\nblock volume = {volume}')
        print(f'normalized area = {area:.15f}\nexponent coefficient = {coefficient:.15f}')


if __name__ == '__main__':
    main()
