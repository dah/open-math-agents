"""Check finite translates of the lattice-annulus construction exactly."""

from collections import defaultdict
from itertools import product


def squared_norm(point):
    return sum(x * x for x in point)


def check_family(row, prime, mesh, radii):
    dimension = len(row)
    shortest_squared = min(
        squared_norm(point)
        for point in product(range(-prime, prime + 1), repeat=dimension)
        if any(point) and sum(a * x for a, x in zip(row, point)) % prime == 0
    )
    # The lattice contains prime times the first unit vector. Every point
    # outside the enumerated box has strictly larger norm.
    assert shortest_squared <= prime**2

    def coset(point):
        residues = tuple(x % mesh for x in point)
        quotient = sum(a * (x // mesh) for a, x in zip(row, point)) % prime
        return residues, quotient

    counts = [0, 0, 0]
    for radius in radii:
        ball = defaultdict(list)
        for point in product(range(1 - radius, radius), repeat=dimension):
            if squared_norm(point) < radius**2:
                ball[coset(point)].append(point)
        double_ball_size = sum(
            squared_norm(point) < (2 * radius) ** 2
            for point in product(range(1 - 2 * radius, 2 * radius), repeat=dimension)
        )
        for length in range(3, 9):
            thickness = ((length - 1) ** 2 // 4) * shortest_squared * mesh**2
            total_sums = 0
            output_cosets = set()
            for points in ball.values():
                shell = {x for x in points if squared_norm(x) > radius**2 - thickness}
                if not shell:
                    continue
                sums = {tuple(a + b for a, b in zip(x, y)) for x in shell for y in shell}
                assert all(squared_norm(z) < (2 * radius) ** 2 for z in sums)
                classes = {coset(z) for z in sums}
                assert len(classes) == 1 and classes.isdisjoint(output_cosets)
                output_cosets.update(classes)
                total_sums += len(sums)
                counts[0] += 1
                counts[1] += len(shell)
                for x in shell:
                    for y in shell:
                        if x >= y:
                            continue
                        step = tuple(b - a for a, b in zip(x, y))
                        assert squared_norm(step) >= shortest_squared * mesh**2
                        assert any(
                            tuple(a + j * h for a, h in zip(x, step)) not in shell
                            for j in range(2, length)
                        )
                        counts[2] += 1
            assert total_sums <= double_ball_size
    return counts


def main():
    # Rows define kernels of dot products modulo the indicated prime.
    families = [
        ((1, 2), 5, 3, (7, 11, 17)),
        ((1, 3), 11, 5, (12, 18, 25)),
        ((1, 2, 3), 7, 3, (6, 9, 12)),
    ]
    results = [check_family(*family) for family in families]
    windows, points, pairs = map(sum, zip(*results))
    print(f"{windows} nonempty translates; {points} points; {pairs} candidate first pairs")
    for m in range(2, 40):
        j = m // 2
        assert j * (m - j) == m**2 // 4
        for x, h in product(range(-9, 10), repeat=2):
            assert (m - j) * x**2 + j * (x + m * h) ** 2 - m * (x + j * h) ** 2 == (
                m * j * (m - j) * h**2
            )


if __name__ == "__main__":
    main()
