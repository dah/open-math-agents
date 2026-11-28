"""Exhaustively compare the covered-set extraction theorem with exact optima."""

from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt


def exact_counts(prime, length):
    size = 1 << prime
    ordered = [0] * size
    covered = [0] * size
    witness = [0] * size
    for start in range(prime):
        for step in range(1, prime):
            edge = sum(1 << ((start + i * step) % prime) for i in range(length))
            ordered[edge] += 1
            covered[edge] = witness[edge] = edge
    for i in range(prime):
        bit = 1 << i
        for high in range(bit, size, 2 * bit):
            for mask in range(high, high + bit):
                ordered[mask] += ordered[mask ^ bit]
                covered[mask] |= covered[mask ^ bit]
                if not witness[mask]:
                    witness[mask] = witness[mask ^ bit]
    alpha = [0] * size
    count = equal = 0
    for mask in range(1, size):
        n = mask.bit_count()
        edge = witness[mask]
        if not edge:
            alpha[mask] = n
            continue
        # Every independent subset must omit at least one vertex of this edge.
        while edge:
            bit = edge & -edge
            alpha[mask] = max(alpha[mask], alpha[mask ^ bit])
            edge ^= bit
        if covered[mask] == mask:
            left = length**2 * alpha[mask] * (ordered[mask] + n)
            right = (length - 1) * (length + 2) * n**2
            assert left >= right, (prime, length, mask)
            count += 1
            equal += left == right
    return count, equal


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-prime", type=int, default=17)
    parser.add_argument("--max-length", type=int, default=7)
    args = parser.parse_args()
    checked = equalities = 0
    for length in range(3, args.max_length + 1):
        coefficient = Fraction((length - 1) * (length + 2), length**2)
        count = equal = 0
        for p in range(length, args.max_prime + 1):
            if all(p % factor for factor in range(2, isqrt(p) + 1)):
                n, e = exact_counts(p, length)
                count += n
                equal += e
        print(f"k={length} coefficient={coefficient} covered={count} equalities={equal}")
        checked += count
        equalities += equal
    print(f"Checked {checked} nonempty covered sets, including {equalities} equalities.")


if __name__ == "__main__":
    main()
