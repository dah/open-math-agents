"""Check the arithmetic cuts in the prime-cycle construction. No random input."""

from math import gcd, isqrt, lcm


def critical_starts(p, step, length, shifts, thresholds):
    # Between successive boundary crossings every wrap and threshold flag is fixed.
    return sorted({(threshold - shift - i * step) % p
                   for i in range(length) for shift in shifts for threshold in thresholds})


def unwrapped(p, start, step, length):
    values = [(start + i * step) % p for i in range(length)]
    return all(y - x == step for x, y in zip(values, values[1:]))


def signed(value, p):
    return (value + p // 2) % p - p // 2


def check_case(p, k, q):
    jmax = 2 * k
    b = lcm(*range(1, jmax + 1))
    assert all(p % v for v in range(2, isqrt(p) + 1))
    assert gcd(p, q * b) == 1 and p > jmax and q > 4 * b
    shifts = (0, p // 2)
    starts_tested = 0
    # An independent direct check includes both orientations and every possible
    # start (by constant wrap flags) of every allowable short arc.
    for magnitude in range(1, p // jmax + 1):
        for step in (-magnitude, magnitude):
            starts = (range(p) if p <= 101 else
                      critical_starts(p, step, k, shifts, (0,)))
            for start in starts:
                assert any(unwrapped(p, start + shift, step, k) for shift in shifts)
                starts_tested += 1

    gap = (b * p + q - 1) // q
    possible = 0
    surviving_steps = set()
    # Exhaust all nonzero original steps. Each suitable small chart imposes its
    # divisibility constraint, regardless of which of its two cuts was used.
    for h in range(1, p):
        candidates = [signed(j * q * h, p) for j in range(1, jmax + 1)]
        short = [e for e in candidates if abs(e) * jmax <= p]
        assert short
        final = signed(b * h, p)
        for e in short:
            if e % q == 0:
                assert final and abs(final) * q <= b * p
        if all(e % q == 0 for e in short):
            possible += 1
            surviving_steps.add(final)

    for step in surviving_steps:
        starts = (range(p) if p <= 101 else
                  critical_starts(p, step, k, (0,), (0, gap)))
        for start in starts:
            values = [(start + i * step) % p for i in range(k)]
            if min(values) >= gap:
                assert all(y - x == step for x, y in zip(values, values[1:]))
            starts_tested += 1
    assert len(surviving_steps) == possible
    return p - 1, possible, starts_tested


if __name__ == "__main__":
    totals = [0, 0, 0]
    for k, p in [(3, 23), (3, 53), (3, 1009), (3, 10007),
                 (4, 101), (4, 65537), (5, 200003)]:
        q = 4 * lcm(*range(1, 2 * k + 1)) + 1
        counts = check_case(p, k, q)
        print(f"k={k}, p={p}, q={q}", *counts)
        totals = [old + new for old, new in zip(totals, counts)]
    assert totals[1] > 0
    print("Nonzero steps, possible steps, starts checked", *totals)
