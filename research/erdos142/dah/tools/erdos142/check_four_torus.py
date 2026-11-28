"""Check the four-term inequality and five-term lift on each cyclic grid."""

from argparse import ArgumentParser


def grid_point(j, modulus):
    # Displacements use the denominator 2*modulus, so both centers are integral.
    main = 2 * (j if 2 * j <= modulus else j - modulus)
    if 3 * abs(main) < modulus:
        return 0, main, main**2
    short = 2 * j - modulus
    if 9 * abs(short) < 2 * modulus:
        return 1, short, short**2 + (2 * modulus)**2
    return None


def check(modulus):
    arc = [grid_point(j, modulus) for j in range(modulus)]
    regular = exceptional = five_term = 0
    for start, x in enumerate(arc):
        if x is None:
            continue
        for step in range(modulus):
            y, z, w = (arc[(start + i * step) % modulus] for i in (1, 2, 3))
            if None in (y, z, w):
                continue
            displacements_are_arithmetic = x[1] + z[1] == 2 * y[1] and y[1] + w[1] == 2 * z[1]
            if displacements_are_arithmetic and x[0] == z[0] and y[0] == w[0]:
                regular += 1
            else:
                assert (x[0], y[0], z[0], w[0]) == (1, 0, 0, 1)
                exceptional += 1
            doubled = 2 * (y[1] - x[1])
            assert (doubled - 4 * step) % (2 * modulus) == 0
            assert doubled**2 <= x[2] + w[2] - y[2] - z[2]
            v = arc[(start + 4 * step) % modulus]
            if v is not None:
                points = (x, y, z, w, v)
                for left, middle, right in zip(points, points[1:], points[2:]):
                    assert left[0] == right[0]
                    assert left[1] + right[1] == 2 * middle[1]
                five_term += 1
    return regular, exceptional, five_term


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-modulus", type=int, default=180)
    args = parser.parse_args()
    ordinary = exceptional = five_term = 0
    for modulus in range(2, args.max_modulus + 1):
        a, b, c = check(modulus)
        ordinary += a
        exceptional += b
        five_term += c
    print(f"Moduli 2 through {args.max_modulus}: {ordinary} ordinary lifts, {exceptional} exceptional.")
    print(f"Checked {ordinary+exceptional} ordered modular four-term progressions.")
    print(f"Checked all {five_term} ordered modular five-term progressions lift.")


if __name__ == "__main__":
    main()
