"""Search the parity lifts of the modulus-182 alphabet from Left to Solve note 181852.

The seed is an affine image of Gavin Theobald's September 2004 alphabet in
Wróblewski's DATABASE.TXT, entry m(28)<=182.

Run with Python 3. The optional argument is the maximum number of projected
digits to replace (0 through 3). All searches are deterministic.
"""

from argparse import ArgumentParser
from collections import deque
from itertools import combinations, product
from math import gcd


MODULUS = 182
SEED = frozenset({
    1, 3, 26, 29, 34, 40, 45, 48, 59, 71, 75, 81, 85, 86,
    90, 96, 100, 112, 118, 123, 126, 137, 142, 145, 157, 168, 173, 180,
})


def parity_components(support, q):
    """Return one lift per signed graph component, or None for conflicting constraints."""
    assert q > 0
    neighbors = {x: [] for x in support}
    for y in support:
        for x in support:
            z = (2 * y - x) % q
            if z not in support or x > z or x == y:
                continue
            carry = (x + z - 2 * y) // q
            difference = 1 ^ (carry & 1)
            neighbors[x].append((z, difference))
            neighbors[z].append((x, difference))

    colors = {}
    components = []
    for root in sorted(support):
        if root in colors:
            continue
        colors[root] = 0
        stack = [root]
        digits = []
        while stack:
            x = stack.pop()
            digits.append(x + q * colors[x])
            for y, difference in neighbors[x]:
                required = colors[x] ^ difference
                if y not in colors:
                    colors[y] = required
                    stack.append(y)
                elif colors[y] != required:
                    return None
        components.append(digits)
    return components


def lifts(components, q):
    for flips in product((0, q), repeat=len(components)):
        yield frozenset((x + flip) % (2 * q)
                        for digits, flip in zip(components, flips) for x in digits)


def progression_free(digits, modulus):
    """Check all ordered first and middle terms, including two-torsion cases."""
    return all((2 * y - x) % modulus not in digits
               for x in digits for y in digits if x != y)


def verify_small_lifts(maximum):
    """Compare the signed-graph solver with all 3^q absent/low/high assignments."""
    for q in range(1, maximum + 1):
        total = 0
        largest = 0
        for mask in range(1 << q):
            support = [x for x in range(q) if mask & (1 << x)]
            expected = set()
            for shifts in product((0, q), repeat=len(support)):
                digits = frozenset(x + t for x, t in zip(support, shifts))
                if progression_free(digits, 2 * q):
                    expected.add(digits)
            components = parity_components(set(support), q)
            actual = set() if components is None else set(lifts(components, q))
            assert actual == expected, (q, support)
            total += len(expected)
            if expected:
                largest = max(largest, len(support))
        print(f"Modulus {2*q}, verified {3**q} assignments, {total} free sets, maximum {largest}")


def shortest_affine_window(digits, modulus):
    """Minimize inclusive width over all invertible multipliers and translations."""
    best = None
    for u in range(1, modulus):
        if gcd(u, modulus) != 1:
            continue
        points = sorted(u * x % modulus for x in digits)
        gaps = [(x - points[i - 1]) % modulus for i, x in enumerate(points)]
        longest = max(gaps)
        for start, gap in zip(points, gaps):
            if gap == longest:
                representative = tuple(sorted((x - start) % modulus for x in points))
                candidate = (1 + representative[-1], representative)
                if best is None or candidate < best:
                    best = candidate
    return best


def support_neighbors(projected, q, distance):
    """Enumerate every liftable support at the specified exchange distance."""
    outside = sorted(set(range(q)) - projected)
    for removed in combinations(sorted(projected), distance):
        core = projected.difference(removed)
        # Every subset of a colorable support is colorable. A failed singleton
        # extension therefore rules out every larger extension containing it.
        viable = []
        if distance:
            viable = [x for x in outside if parity_components(core | {x}, q) is not None]
        for added in combinations(viable, distance):
            support = core.union(added)
            components = parity_components(support, q)
            if components is not None:
                yield support, components


def search(distance):
    q = MODULUS // 2
    projected = {x % q for x in SEED}
    colorable_count = 0
    lift_count = 0
    best = None
    best_direct = None
    for _, components in support_neighbors(projected, q, distance):
        colorable_count += 1
        for digits in lifts(components, q):
            assert len(digits) == len(SEED) and progression_free(digits, MODULUS)
            lift_count += 1
            candidate = shortest_affine_window(digits, MODULUS)
            if best is None or candidate < best:
                best = candidate
            if len(SEED - digits) <= 1 and (best_direct is None or candidate < best_direct):
                best_direct = candidate
    return colorable_count, lift_count, best, best_direct


def explore_component(radius):
    """Quotient by invertible affine maps of the projection, including translations."""
    q = MODULUS // 2
    projected = {x % q for x in SEED}
    seed = shortest_affine_window(projected, q)[1]
    pending = deque([seed])
    indices = {seed: 0}
    while pending:
        current = pending.popleft()
        support = set(current)
        neighbors = set()
        for distance in range(1, radius + 1):
            for adjacent, _ in support_neighbors(support, q, distance):
                canonical = shortest_affine_window(adjacent, q)[1]
                if canonical not in indices:
                    indices[canonical] = len(indices)
                    pending.append(canonical)
                neighbors.add(indices[canonical])
        extensions = [d for d in range(q) if d not in support
                      and parity_components(support | {d}, q) is not None]
        components = parity_components(support, q)
        windows = [shortest_affine_window(d, MODULUS) for d in lifts(components, q)]
        width, witness = min(windows)
        assert progression_free(frozenset(witness), MODULUS)
        print(f"Class {indices[current]}, widths from {width}, lifts {len(windows)}, "
              f"neighbor classes {sorted(neighbors)}, extensions {extensions}")
        print(f"  Projection {list(current)}")
    print(f"Component exhausted after {len(indices)} affine classes")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("radius", nargs="?", type=int, default=1, choices=range(4))
    parser.add_argument("--component", action="store_true", help="iterate exchanges to exhaustion")
    parser.add_argument("--verify-through", type=int, metavar="Q",
                        help="exhaustively compare all lifts for half-moduli 1 through Q")
    args = parser.parse_args()
    if args.verify_through is not None:
        if args.verify_through < 1:
            parser.error("Q must be positive")
        verify_small_lifts(args.verify_through)
        return
    assert progression_free(SEED, MODULUS)
    if args.component:
        explore_component(args.radius)
        return
    for distance in range(args.radius + 1):
        count, num_lifts, best, direct = search(distance)
        print(f"Projected exchanges {distance}, colorable supports {count}, lifts {num_lifts}")
        if best is not None:
            width, digits = best
            assert progression_free(frozenset(digits), MODULUS)
            print(f"Shortest inclusive width {width}, digits {list(digits)}")
        if direct is not None:
            print(f"Shortest width with at most one original digit replaced {direct[0]}")


if __name__ == "__main__":
    main()
