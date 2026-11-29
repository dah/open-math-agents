"""Independently materialize each supplemental window and check its endpoints."""

from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import prod
from pathlib import Path

import numpy as np

import check_zero_fiber


HERE = Path(__file__).resolve().parent


@lru_cache(maxsize=80)
def layer(sides, energy):
    if energy < 0:
        return np.empty(0, dtype=np.int64)
    if not sides:
        return np.array([0] if energy == 0 else [], dtype=np.int64)
    q = sides[-1]
    radix = prod(2*t-1 for t in sides[:-1])
    return np.concatenate([layer(sides[:-1], energy-((2*x-q+1)**2-1)//8) + x*radix for x in range(q)])


def expand(row, parent):
    kind = row[0]
    if kind == 'integer':
        return np.array(parent['integer'][str(row[1])]['points'])
    if kind == 'split':
        left, right = (expand(child, parent) for child in row[1:])
        return np.r_[left, right + left[-1] + max(left[-1], right[-1]) + 1]
    if kind == 'digit':
        _, high, key, a, b, cutoff = row
        h = expand(high, parent)
        source = parent['modular'][key]
        m = source['m']
        s = np.sort((a*np.array(source['points']) + b) % m)
        return np.r_[(m*h[:-1,None]+s).ravel(), m*h[-1]+s[s <= cutoff]]
    sides = tuple(row[1])
    radix = prod(2*t-1 for t in sides)
    if kind in ('sphere', 'crop'):
        values = layer(sides, row[2])
        lo, stop = (0, row[4]) if kind == 'sphere' else (row[4], row[5]+1)
        return values[(lo <= values) & (values < stop)] - lo
    if kind == 'sparse':
        levels = row[2]
    else:
        assert kind == 'weak'
        _, _, q, mode, energy, _, _ = row
        center = (q-1 if q % 2 == 0 else q-2 if mode == 0 else q-1)
        levels = [energy - abs(2*x-center)//2 for x in range(q)]
    return np.concatenate([t*radix+layer(sides, e) for t, e in enumerate(levels) if e >= 0])


def run(parent_file):
    raw = parent_file.read_bytes()
    assert sha256(raw).hexdigest() == '6fcc3d60ea6a9a2581fc3fced8b49f69eb665faa28d061af0247aee5605031bb'
    parent = json.loads(raw)
    data = json.loads((HERE/'uniform-crop-certificate.json').read_text())
    zero = json.loads((HERE/'zero-fiber-certificate.json').read_text())
    h, digits, extra = check_zero_fiber.coordinates(zero)
    special = {'zero': np.sort(np.r_[(275*np.array(h)[:,None]+digits).ravel(),275*np.array(extra)])}
    for key, pts in data['high_sets'].items():
        assert len(set(pts)) == len(pts)
        doubled = {2*x for x in pts}
        assert all(x+y not in doubled for x,y in combinations(pts,2))
        special[key] = np.array(pts)
    @lru_cache(maxsize=4)
    def get(rid):
        a = expand(parent['rows'][rid], parent) if isinstance(rid, int) else special[rid]
        assert np.all(a[1:] > a[:-1])
        return a
    for rid, first, count, width in data['clips']:
        a = get(rid)[first:first+count]
        assert len(a) == count and int(a[-1])-int(a[0])+1 == width
    square = data['square']
    d = set(square['extras'])
    for i,t in zip(square['digits'],square['shifts'],strict=True):
        d.update(i+275*((j+t)%275) for j in square['digits'])
    assert len(d) == 1610 and all((2*x-y)%75625 not in d for x in d for y in d if x != y)
    for rid, first, count, a, b, take, width in data['products']:
        high = get(rid)[first:first+count]
        high = high - high[0]
        low = np.array(sorted((a*x+b)%75625 for x in d))
        assert len(np.unique(low)) == len(d)
        pts = np.r_[(75625*high[:-1,None]+low).ravel(),75625*high[-1]+low[:take]]
        assert len(pts) == (count-1)*len(d)+take and np.all(pts[1:]>pts[:-1])
        assert pts[0] >= 0 and int(pts[-1])+1 == width
    print(f'Expanded and checked {len(data["clips"])} windows and {len(data["products"])} products.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('parent_certificate', type=Path)
    run(parser.parse_args().parent_certificate)
