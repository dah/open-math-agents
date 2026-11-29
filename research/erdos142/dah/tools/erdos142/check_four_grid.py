"""Check the four-term height obstructions on grids of orders nine and 23."""

from collections import Counter
from itertools import combinations
import json
from math import comb
from pathlib import Path


def word(m, start, step):
    return tuple((start+i*step) % m for i in range(4))


def balanced_support(m, family):
    balance = Counter()
    for start, step, weight in family:
        assert 0 <= start < m and 0 < step < m and weight > 0
        for vertex, sign in zip(word(m,start,step),(1,-1,-1,1)):
            balance[vertex] += sign*weight
    assert balance and all(total == 0 for total in balance.values())
    return set(balance)


def nine():
    families = [[(0,3,1),(3,3,1),(6,3,1)], [(0,1,1),(2,1,1),(1,4,1)]]
    shapes = []
    for family in families:
        support = balanced_support(9,family)
        shapes.extend({(a*i+b)%9 for i in support}
                      for a in (1,2,4,5,7,8) for b in range(9))
    for selection in combinations(range(9),6):
        assert any(shape.issubset(selection) for shape in shapes)
    return comb(9,6)


def prime_grid(data):
    modulus, threshold = data['modulus'], data['excluded_size']
    assert (modulus, threshold) == (23,14)
    covered = set()
    all_shapes = set()
    for family in data['balanced_families']:
        support = balanced_support(modulus,family)
        for a in range(1,modulus):
            for b in range(modulus):
                shape = frozenset((a*i+b)%modulus for i in support)
                if shape in all_shapes:
                    continue
                all_shapes.add(shape)
                # Two excluded vertices can always be sent to 0 and 1.
                if 0 in shape or 1 in shape:
                    continue
                shape_bits = sum(1 << i for i in shape)
                pool = [1 << i for i in range(2,modulus) if i not in shape]
                for extra in combinations(pool,threshold-len(shape)):
                    covered.add(shape_bits+sum(extra))
    assert len(covered) == comb(modulus-2,threshold)
    height = dict(data['witness'])
    assert len(height) == threshold-1
    progressions = 0
    for x in height:
        for d in range(1,modulus):
            i,j,l,h = word(modulus,x,d)
            if all(t in height for t in (j,l,h)):
                assert height[i]+height[h] > height[j]+height[l]
                progressions += 1
    return len(all_shapes), len(covered), progressions


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('four-grid23.json').read_text())
    shapes, checked, progressions = prime_grid(data)
    print(f'Checked all {nine()} six-point choices modulo nine.')
    print(f'{shapes} affine supports cover all {checked} normalized choices modulo 23.')
    print(f'The 13-point witness passes all {progressions} directed nonconstant progressions.')
