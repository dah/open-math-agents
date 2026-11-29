"""Replay the all-size exponent using the team's pinned interval and cyclic witnesses."""

from argparse import ArgumentParser
from bisect import bisect_right
from dataclasses import dataclass
from functools import cache
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, prod
from pathlib import Path
from typing import Callable
from urllib.request import urlopen

import check_zero_fiber


HERE = Path(__file__).resolve().parent
PARENT = 'https://raw.githubusercontent.com/connoranderson/open-math-agents/5650e70a91a0e053a4da46073b6b05ad0d031622/research/erdos-142/wroblewski-599-400/certificate.json'
DIGEST = '6fcc3d60ea6a9a2581fc3fced8b49f69eb665faa28d061af0247aee5605031bb'


@dataclass
class OrderedSet:
    count: int
    width: int  # All coordinates lie in [0, width).
    at: Callable[[int], int]  # Indexed in increasing order, starting at zero.

    def clip(self, first, count):
        assert 0 <= first and 1 <= count <= self.count - first
        low = self.at(first)
        return OrderedSet(count, self.at(first + count - 1) - low + 1,
                          lambda rank: self.at(first + rank) - low)


def listed(points):
    assert points and min(points) >= 0 and points == sorted(set(points))
    return OrderedSet(len(points), points[-1] + 1, points.__getitem__)


def product_row(high, modulus, digits, take):
    """The last occupied high row keeps the first `take` low residues."""
    assert high.count and 0 <= take <= len(digits) and digits
    assert take or high.count >= 2
    def at(rank):
        row, slot = divmod(rank, len(digits))
        return modulus * high.at(row) + digits[slot]
    count = (high.count - 1) * len(digits) + take
    width = (high.width - 1) * modulus + (digits[take - 1] + 1 if take else 0)
    return OrderedSet(count, width, at)


@cache
def radix(sides):
    return prod(2 * q - 1 for q in sides)


@cache
def sphere_prefix(sides, energy, stop):
    if energy < 0 or stop <= 0:
        return 0
    if not sides:
        return int(energy == 0)
    q = sides[-1]
    assert q >= 2 and q % 2 == 0
    weight = radix(sides[:-1])
    full = (weight + 1) // 2
    return sum(sphere_prefix(sides[:-1], energy - ((2*x-q+1)**2-1)//8,
                             min(stop - x*weight, full)) for x in range(q))


def sphere_slice(sides, energy, low, stop):
    """Select by binary search on exact prefix counts without expanding huge sets."""
    before = sphere_prefix(sides, energy, low)
    count = sphere_prefix(sides, energy, stop) - before
    def at(rank):
        left, right = low, stop - 1
        while left < right:
            mid = (left + right) // 2
            if sphere_prefix(sides, energy, mid + 1) > before + rank:
                right = mid
            else:
                left = mid + 1
        return left - low
    return OrderedSet(count, stop - low, at)


class ParentCatalog:
    def __init__(self, data):
        self.data = data

    @cache
    def integer(self, label):
        points = self.data['integer'][str(label)]['points']
        check_zero_fiber.ordinary(points)
        return listed(points)

    @cache
    def alphabet(self, label, a, b):
        row = self.data['modular'][label]
        modulus = row['m']
        digits = sorted((a*x+b) % modulus for x in row['points'])
        check_zero_fiber.modular(digits, modulus)
        return modulus, digits

    def reconstruct(self, row):
        kind = row[0]
        if kind == 'integer':
            return self.integer(row[1])
        if kind == 'digit':
            _, earlier, label, a, b, cutoff = row
            high = self.reconstruct(earlier)
            modulus, digits = self.alphabet(label, a, b)
            result = product_row(high, modulus, digits, bisect_right(digits, cutoff))
            # Subsequent split rows use the original padded width for their translation.
            return OrderedSet(result.count, (high.width-1)*modulus+cutoff+1, result.at)
        if kind == 'split':
            left, right = (self.reconstruct(r) for r in row[1:])
            shift = left.width + max(left.width, right.width) - 1
            return OrderedSet(left.count + right.count, shift + right.width,
                              lambda i: left.at(i) if i < left.count else shift + right.at(i-left.count))
        sides = tuple(row[1])
        assert all(type(q) is int and q >= 2 and q % 2 == 0 for q in sides)
        if kind in ('sphere', 'crop'):
            energy, claimed = row[2:4]
            low, stop = (0, row[4]) if kind == 'sphere' else (row[4], row[5] + 1)
            assert 0 <= low < stop
            result = sphere_slice(sides, energy, low, stop)
            assert result.count == claimed
            return result
        if kind == 'weak':
            _, _, q, shape, energy, claimed, width = row
            assert q >= 1 and shape in (0, 1)
            if q % 2 == 0:
                charges = [abs(2*x-(q-1))//2 for x in range(q)]
            elif shape == 0:
                charges = [abs(2*x-(q-2))//2 for x in range(q)]
            else:
                charges = [abs(x-q//2) for x in range(q)]
            levels = [energy - c for c in charges]
        else:
            assert kind == 'sparse'
            _, _, levels, claimed, width = row
        for x, y in combinations(range(len(levels)), 2):
            z = 2*y-x
            if z < len(levels) and min(levels[x], levels[y], levels[z]) >= 0:
                assert levels[x]+levels[z] <= 2*levels[y]
                assert not levels[x] == levels[y] == levels[z]
        m = radix(sides)
        inner = (m+1)//2
        assert width == (len(levels)-1)*m+inner
        parts = [sphere_slice(sides, e, 0, inner) for e in levels]
        ends, total = [], 0
        for part in parts:
            total += part.count
            ends.append(total)
        assert total == claimed
        def at(rank):
            slot = bisect_right(ends, rank)
            previous = ends[slot-1] if slot else 0
            return m*slot + parts[slot].at(rank-previous)
        return OrderedSet(total, width, at)


def zero_row():
    data = json.loads((HERE/'zero-fiber-certificate.json').read_text())
    *_, size, width = check_zero_fiber.verify(data)
    high, digits, extra = check_zero_fiber.coordinates(data)
    pts = sorted([275*h+s for h in high for s in digits] + [275*h for h in extra])
    row = listed(pts)
    assert (row.count, row.width) == (size, width)
    return row


def verify(parent, supplement):
    a, b = supplement['power']
    assert a > b > 0
    catalog = ParentCatalog(parent)
    rows = [catalog.reconstruct(row) for row in parent['rows']]
    zero = zero_row()
    square_data = supplement['square']
    base = 275
    modulus = base**2
    square = sorted({r+base*((s+t) % base) for r, t in zip(square_data['digits'], square_data['shifts'], strict=True)
                     for s in square_data['digits']} | set(square_data['extras']))
    assert len(square) == 1610
    check_zero_fiber.modular(square, modulus)
    special = {'zero': zero}
    for name, points in supplement['high_sets'].items():
        check_zero_fiber.ordinary(points)
        special[name] = listed(points)
    def source(rid):
        return rows[rid] if isinstance(rid, int) else special[rid]
    span_sets = rows + [zero]
    for rid, first, count, width in supplement['clips']:
        clipped = source(rid).clip(first, count)
        assert clipped.width == width
        span_sets.append(clipped)
    for rid, first, count, multiplier, shift, take, width in supplement['products']:
        assert gcd(multiplier, modulus) == 1
        high = source(rid).clip(first, count)
        digits = sorted((multiplier*x+shift) % modulus for x in square)
        witness = product_row(high, modulus, digits, take)
        assert witness.width == width
        span_sets.append(witness)

    through = 0
    for witness in sorted(span_sets, key=lambda r: r.width):
        assert witness.count > 0 and 0 <= witness.at(0) <= witness.at(witness.count-1) < witness.width
        if witness.count > through:
            assert witness.width**b <= (through+1)**a, f'gap begins at {through+1}'
            through = witness.count
    step = parent['induction']
    sides = tuple(step['digits'])
    m, d, factor, start = step['modulus'], step['count'], step['factor'], step['start']
    assert m == radix(sides) and d == sphere_prefix(sides, step['energy'], (m+1)//2)
    assert 1 < factor < d and through >= d*start and start*(d-factor) >= d-1
    assert m**b <= factor**a
    print(f'{len(rows)} parent rows, {len(supplement["clips"])} clips and {len(supplement["products"])} products')
    print(f'All cardinalities through {through:,} covered. Induction holds for exponent {a}/{b}.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--parent-certificate', type=Path, help='local copy of the pinned parent JSON')
    args = parser.parse_args()
    if args.parent_certificate:
        raw = args.parent_certificate.read_bytes()
    else:
        with urlopen(PARENT, timeout=30) as response:
            raw = response.read()
    assert sha256(raw).hexdigest() == DIGEST
    verify(json.loads(raw), json.loads((HERE/'uniform-crop-certificate.json').read_text()))
