"""Reconstruct the extra residue above an affine copy of Wróblewski's W32."""

from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from pathlib import Path
import json

from check_zero_fiber import ordinary, modular


MODULUS = 397
WIDTH = 5287
EXTRA = 133


@cache
def maximal_fibers(length):
    for count in range(length, 0, -1):
        fibers = [s for s in combinations(range(length), count)
                  if all(2*y-x not in s for x, y in combinations(s, 2))]
        if fibers:
            return fibers


def conflicts(first, second):
    return (first+second == 2*EXTRA or first+EXTRA == 2*second
            or second+EXTRA == 2*first)


def reconstruct(digits):
    residues = sorted((44*r+29) % MODULUS for r in digits)
    modular(residues, MODULUS)
    assert EXTRA not in residues
    choices = {r: [tuple(r+MODULUS*x for x in s)
                   for s in maximal_fibers(1+(WIDTH-1-r)//MODULUS)]
               for r in residues}
    edges = [(r,s) for r,s in combinations(residues, 2)
             if 0 in ((r+s-2*EXTRA) % MODULUS, (r+EXTRA-2*s) % MODULUS,
                      (s+EXTRA-2*r) % MODULUS)]
    touched = {r for edge in edges for r in edge}
    order = sorted(touched, key=lambda r: (len(choices[r]), r))
    selected = {r: choices[r][0] for r in residues if r not in touched}

    def search(index):
        if index == len(order):
            return sorted([EXTRA] + [x for fiber in selected.values() for x in fiber])
        r = order[index]
        neighbors = [s for s in selected if (min(r,s),max(r,s)) in edges]
        for fiber in choices[r]:
            if any(conflicts(x,y) for s in neighbors for x in fiber for y in selected[s]):
                continue
            selected[r] = fiber
            result = search(index+1)
            if result is not None:
                return result
            del selected[r]

    points = search(0)
    assert points is not None and len(points) == 345
    ordinary(points)
    return points, len(edges)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('parent_certificate', type=Path)
    parser.add_argument('--coordinates', action='store_true')
    args = parser.parse_args()
    parent = json.loads(args.parent_certificate.read_text())
    pts, edges = reconstruct(parent['modular']['W32']['points'])
    print(f'{len(pts)} progression-free points, width {pts[-1]-pts[0]+1}, {edges} residue pairs')
    if args.coordinates:
        print(json.dumps(pts))
