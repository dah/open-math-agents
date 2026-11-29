"""Exact finite checks of the random-progression restriction and its pinned counts."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def pin(size, mask, k, j):
    return [sum(all(0 <= x+(i-j)*d < size and (mask >> (x+(i-j)*d)) & 1
                    for i in range(k)) for d in range(1-size,size))
            for x in range(size) if mask >> x & 1]


def finite_interval():
    comparisons = 0
    for k in (3,4):
        extremum = [0]
        for n in range(1,14):
            masks = range(1,1 << n)
            best = max(mask.bit_count() for mask in masks if not any(
                all(mask >> (x+i*d) & 1 for i in range(k))
                for d in range(1,(n-1)//(k-1)+1) for x in range(n-(k-1)*d)))
            extremum.append(best)
        for n in range(k,12):
            P = next(t for t in (7,11,13,17,19,23,29) if t>2*n)
            for mask in range(1,1 << n):
                for j in range(k):
                    counts = pin(n,mask,k,j)
                    for cutoff in set(counts):
                        rare = sum(v <= cutoff for v in counts)
                        for m in range(1,min(13,P)+1):
                            # Pair-sampling before the half-loss simplification.
                            lhs = rare*m*((P-1)-(cutoff-1)*(m-1))
                            assert lhs <= extremum[m]*P*(P-1)
                            comparisons += 1
    return comparisons


def finite_field():
    # Check the exact one-point/two-point sampling probabilities in F_3^2.
    points = list(product(range(3),repeat=2))
    lines = {frozenset(((x+i*s)%3,(y+i*t)%3) for i in range(3))
             for x,y in points for s,t in points if (s,t)!=(0,0)}
    assert len(lines) == 12
    assert all(sum(x in line for line in lines) == 4 for x in points)
    assert all(sum(x in line and y in line for line in lines) == 1
               for x,y in combinations(points,2))
    for mask in range(1,1<<9):
        chosen = {x for i,x in enumerate(points) if mask>>i&1}
        counts = {x: sum(((2*x[0]-y[0])%3,(2*x[1]-y[1])%3) in chosen for y in chosen)
                  for x in chosen}
        for cut in set(counts.values()):
            rare = {x for x in chosen if counts[x]<=cut}
            for line in lines:
                seen = rare & line
                edges = int(len(seen)==3)
                assert len(seen)-edges <= 2
            # Each unoriented line has six ordered progressions.
            assert sum(len(rare & line)-int(line<=rare) for line in lines) >= len(rare)*4-len(rare)*(cut-1)
    return len(lines)


if __name__ == '__main__':
    print(f'interval comparisons = {finite_interval()}')
    print(f'affine lines checked in the nine-point plane = {finite_field()}')
    # The three-point probability law in the cap-capacity variational bound.
    law = [F(49,100),F(49,100),F(2,100)]
    average = [sum(law[t]*law[(2*i-t)%3] for t in range(3)) for i in range(3)]
    assert average == [F(2597,10000),F(2597,10000),F(4806,10000)]
    print(f'law of the midpoint of two independent draws = {average}')
