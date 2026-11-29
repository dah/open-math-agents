"""Check the carry-word inequality, Hall deficiencies and extremal rectangles."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from random import Random


def carry_word(a, b, q, d):
    word = carry = 0
    for i in range(d):
        a, x = divmod(a, q)
        b, y = divmod(b, q)
        carry = (x + y + carry) // q
        word |= carry << i
    return word


@cache
def log_bounds(x):
    assert x >= 1
    if x > 2:
        a, b = log_bounds(x/2)
        c, d = log_bounds(F(2))
        return a+c, b+d
    z = (x-1)/(x+1)
    low = 2*sum(z**(2*i+1)/(2*i+1) for i in range(24))
    return low, low + 2*z**49/(49*(1-z*z))


@cache
def check_bound(q, d, size_product, count):
    rectangle = (q+1)**2//4
    ratio = F(q*q, rectangle)
    deficit = F(q**(2*d), size_product)
    if ratio == 2:
        assert F(2**d, count) <= deficit
    elif count & (count-1) == 0:
        assert ratio**(d - (count.bit_length()-1)) <= deficit
    else:
        lhs = log_bounds(F(2**d, count))[1]*log_bounds(ratio)[1]
        rhs = log_bounds(F(2))[0]*log_bounds(deficit)[0]
        assert lhs <= rhs, (q, d, size_product, count)


def check_subsets(q, d):
    size = q**d
    rows = [[1 << carry_word(i, j, q, d) for j in range(size)] for i in range(size)]
    tests = 0
    for b in range(1, 1 << size):
        bs = [i for i in range(size) if b >> i & 1]
        line = []
        for row in rows:
            mask = 0
            for j in bs:
                mask |= row[j]
            line.append(mask)
        unions = [0]*(1 << size)
        for a in range(1, 1 << size):
            bit = a & -a
            unions[a] = unions[a ^ bit] | line[bit.bit_length()-1]
            if a <= b:
                check_bound(q, d, a.bit_count()*len(bs), unions[a].bit_count())
                tests += 1
    return tests


def check_couplings(rng):
    tests = 0
    for q in range(2, 7):
        for _ in range(16):
            mass = rng.randint(2, 7)
            x = sorted(rng.choices(range(q), k=mass))
            y = sorted(rng.choices(range(q), k=mass))
            for incoming in (0, 1):
                for out in (0, 1):
                    cost = [[(i+j+incoming)//q == out for j in range(q)] for i in range(q)]
                    attained = min(sum(cost[i][j] for i, j in zip(x, ys)) for ys in set(permutations(y)))
                    deficiency = 0
                    for mask in range(1, 1 << q):
                        s = {i for i in range(q) if mask >> i & 1}
                        t = {j for j in range(q) if all(cost[i][j] for i in s)}
                        deficiency = max(deficiency, sum(i in s for i in x)+sum(j in t for j in y)-mass)
                    assert attained == deficiency
                    tests += 1
    return tests


def check_rectangles():
    total = 0
    for q in range(2, 15):
        for incoming, out in product((0, 1), repeat=2):
            sizes = []
            for lo, hi in combinations_with_replacement(range(q), 2):
                for l, r in combinations_with_replacement(range(q), 2):
                    if (lo+l+incoming)//q == (hi+r+incoming)//q == out:
                        sizes.append((hi-lo+1)*(r-l+1))
            expected = (q+1)**2//4 if incoming == out else q*q//4
            assert max(sizes) == expected
            total += 1
    return total


if __name__ == "__main__":
    print("subset pairs up to exchanging inputs", sum(check_subsets(q, d) for q, d in [(2, 3), (3, 2), (4, 1), (5, 1), (7, 1)]))
    print("exact coupling extrema", check_couplings(Random(142)))
    print("rectangle extrema", check_rectangles())
