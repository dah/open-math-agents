"""Check the exact odd-step formula by integer enumeration and partition tests."""

from itertools import product
from math import isqrt


def least_factor(k):
    return next((d for d in range(2, isqrt(k) + 1) if k % d == 0), k)


def lower_witness(n, p):
    k = p + 1
    q, r = divmod(n, p)
    if n <= least_factor(k) * p:
        holes = range(n % k, n, k)
        size = n - n // k
    elif r == 0:
        holes = range(p, n, p)
        size = n - q + 1
    elif r == 1 and q % 2 == 0:
        holes = range(p, n-1, p)
        size = n - q + 1
    else:
        holes = range(r, n, p)
        size = n - q
    return size, ((1 << n) - 1) ^ sum(1 << i for i in holes)


def contains_progression(mask, n, p):
    for step in range(1, (n-1)//p + 1, 2):
        runs = mask
        length = 1
        while runs and length < p:
            runs &= runs >> (length * step)
            length *= 2
        if runs & (mask >> (p * step)):
            return True
    return False


def gap_words(slots, deficit, k, at=-1, holes=0):
    if slots == 1:
        if 0 <= deficit < k:
            yield holes
        return
    low = max(0, deficit - (slots-1)*(k-1))
    for u in range(low, min(k-1, deficit) + 1):
        h = at + k - u
        yield from gap_words(slots-1, deficit-u, k, h, holes | (1 << h))


def finite_extrema():
    comparisons = words = 0
    for p, limit in [(4, 60), (8, 68), (16, 105), (32, 219), (64, 449)]:
        lengths = set(range(1, limit+1))
        if p == 16:
            for n in range(273, 401):
                size, _ = lower_witness(n, p)
                if (n-size)*(p+1)-n-1 <= 5:
                    lengths.add(n)
        for n in sorted(lengths):
            size, witness = lower_witness(n, p)
            assert witness.bit_count() == size
            assert not contains_progression(witness, n, p)
            comparisons += 1
            slots = n-size  # one more selected site than the proposed maximum
            deficit = slots*(p+1)-n-1
            if slots == 0 or deficit < 0:
                continue
            full = (1 << n)-1
            for holes in gap_words(slots, deficit, p+1):
                assert holes.bit_count() == slots-1 and holes <= full
                assert contains_progression(full ^ holes, n, p)
                words += 1
    return comparisons, words


def four_gap_check():
    k = 17
    count = 0
    for gaps in product(range(1, k+1), repeat=4):
        if sum(gaps) <= 3*k:
            continue
        holes = [gaps[0], sum(gaps[:2]), sum(gaps[:3])]
        possible = len({x % 3 for x in holes}) == 3
        assert possible == (gaps[1] % 3 == gaps[2] % 3 != 0)
        count += 1
    return count


def partition_check():
    checked = 0
    for k, limit in [(17, 1000), (257, 3000)]:
        low, high = k+2, 2*k-8
        for m in range(k+1, limit+1):
            if m <= 2*k+3 or 2*low <= m <= 2*(2*k-6) or 3*low <= m <= 3*high:
                continue
            j = max(4, (m+2+high-1)//high)
            assert j*low+2 <= m <= j*high-2
            widths = [low]*j
            widths[-1] += 2
            for i in range(j):
                capacity = high - 2*(i == 0) - widths[i]
                widths[i] += min(m-sum(widths), capacity)
            assert sum(widths) == m
            cuts = [0]
            for width in widths:
                cuts.append(cuts[-1] + width)
            shifted = [0] + [c+2 for c in cuts[1:-1]] + [m]
            for left, right in [(cuts, shifted), (shifted, cuts)]:
                endpoints = {i for cut in right[1:-1] for i in (cut, cut+1)}
                for start, end in zip(left, left[1:]):
                    assert low <= end-start <= high
                    assert sum(start+1 < i < end for i in endpoints) <= 2
                own = {i for cut in left[1:-1] for i in (cut, cut+1)}
                assert own.isdisjoint(endpoints)
            checked += 1
    return checked


if __name__ == "__main__":
    lengths, masks = finite_extrema()
    print(f"{lengths} interval extrema, {masks} candidate complements")
    print(f"{four_gap_check()} four-gap residue tests")
    print(f"{partition_check()} pairs of variable-width partitions")
