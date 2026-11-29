"""Finite checks for arbitrary-host extraction and the two successive circle lifts."""

from argparse import ArgumentParser


def extrema(universe, k):
    """Delete one vertex of a forbidden edge, in every possible way."""
    edges = [tuple(1 << (x+i*d) for i in range(k))
             for d in range(1, (universe-1)//(k-1)+1)
             for x in range(universe-(k-1)*d)]
    edges = [(sum(vertices), vertices) for vertices in edges]
    size = bytearray(1 << universe)
    for mask in range(1, len(size)):
        for edge, vertices in edges:
            if mask & edge == edge:
                size[mask] = max(size[mask ^ bit] for bit in vertices)
                break
        else:
            size[mask] = mask.bit_count()
    for mask in range(1, len(size)):
        n = mask.bit_count()
        bound = (16*(k-1)*n*n-4*((n-1)**2//4)) * size[(1 << n)-1]
        assert 64*(k-1)*n*n*size[mask] >= bound
    return len(size)-1


def in_five_arc(numer, denom):
    """Normalized gaps have radii 1/7 about 0 and 1/14 about 1/2."""
    x = numer % denom
    return 7*min(x, denom-x) > denom and 7*abs(2*x-denom) > denom


def check_labels(limit):
    checked = 0
    for p in range(2, limit+1):
        progressions = []
        for x in range(p):
            for h in range(p):
                ts = [(x+j*h) % p for j in range(5)]
                if all(in_five_arc(t, p) for t in ts):
                    progressions.append([(2*t) % p for t in ts])
        for m in range(1, 6):
            for offset in range(2*p):
                # First lift u=(2*t mod p)/p and second angle (m*u/2)+offset/(2p).
                for us in progressions:
                    if not all(in_five_arc(m*u+offset, 2*p) for u in us):
                        continue
                    labels = [(m*u+offset)//p-offset//p for u in us]
                    assert all(0 <= z <= m for z in labels)
                    assert all(a+c == 2*b for a, b, c in zip(labels, labels[1:], labels[2:]))
                    checked += 1
    return checked


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--universe', type=int, default=16)
    parser.add_argument('--max-modulus', type=int, default=28)
    args = parser.parse_args()
    if not 1 <= args.universe <= 24 or args.max_modulus < 2:
        parser.error('The universe must be between 1 and 24, and the maximum modulus at least 2.')
    total = sum(extrema(args.universe, k) for k in range(3, 8))
    labels = check_labels(args.max_modulus)
    print(f'{total} nonempty host/length comparisons; {labels} two-lift progressions checked.')


if __name__ == '__main__':
    main()
