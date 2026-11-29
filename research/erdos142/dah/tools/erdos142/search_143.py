"""Search for a 59-point four-term-free subset of [0,143) near six known seeds."""

import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import re
import subprocess


N = 143
# Walker, arXiv:2203.06045. Coordinates are residues modulo 55.
WALKER = (0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37,
          39, 41, 42, 45, 47)
# Cariboni's witnesses for 141 and 142 in https://oeis.org/A003003/a003003_1.txt.
# The archive uses one-based positions.
CARIBONI = {
    141: (1, 2, 3, 5, 6, 8, 12, 13, 14, 16, 17, 19, 21, 24, 27, 28, 31, 33,
          36, 37, 42, 43, 44, 59, 61, 63, 66, 68, 69, 74, 76, 77, 79, 80, 81,
          88, 92, 98, 100, 106, 109, 111, 114, 115, 118, 121, 123, 125, 126, 128,
          129, 130, 134, 136, 137, 139, 140, 141),
    142: (1, 2, 3, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 27, 28, 29, 31, 32, 34,
          35, 40, 55, 56, 57, 61, 62, 64, 65, 66, 72, 73, 74, 76, 77, 79, 99,
          100, 102, 106, 107, 109, 110, 111, 115, 116, 122, 124, 126, 127, 129,
          130, 131, 135, 137, 138, 140, 141, 142),
}


def four_progressions(n):
    return [tuple(a + i*d for i in range(4)) for d in range(1, (n - 1)//3 + 1)
            for a in range(n - 3*d)]


def canonical(points):
    return min(tuple(sorted(points)), tuple(sorted(N - 1 - x for x in points)))


def seeds():
    found = {}
    for a in range(1, 55):
        if gcd(a, 55) != 1:
            continue
        for b in range(55):
            digits = {(a*x + b) % 55 for x in WALKER}
            points = [x for x in range(N) if x % 55 in digits]
            if len(points) >= 58:
                found.setdefault(canonical(points), f'walker-{a}-{b}')
    for width, coords in CARIBONI.items():
        for offset in range(N - width + 1):
            points = [x - 1 + offset for x in coords]
            found.setdefault(canonical(points), f'cariboni-{width}-{offset}')
    return found


def cardinality(kind, count, terms):
    return f'(assert ((_ {kind} {count}) {" ".join(terms)}))'


def free(mask):
    return all(not (mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d)))
               for d in range(1, (mask.bit_length() - 1)//3 + 1))


def allowed_additions(mask):
    forbidden = mask
    for d in range(1, (N - 1)//3 + 1):
        a, b, c = mask >> d, mask >> (2*d), mask >> (3*d)
        forbidden |= (a & b & c) | ((mask & b & c) << d)
        forbidden |= ((mask & a & c) << (2*d)) | ((mask & a & b) << (3*d))
    return ((1 << N) - 1) & ~forbidden


def expansions(points, spaces):
    """Insert nonnegative gaps in coordinate order, including before and after the set."""
    suffixes = [0] * (len(points) + 1)
    for i in range(len(points) - 1, -1, -1):
        suffixes[i] = suffixes[i + 1] | (1 << points[i])

    def extend(mask, first, placed):
        if placed == spaces:
            yield mask
            return
        for i in range(first, len(suffixes)):
            suffix = suffixes[i] << placed
            fixed = mask ^ suffix
            if not free(fixed):
                break  # Later cuts fix an even longer prefix containing this progression.
            yield from extend(fixed | (suffix << 1), i, placed + 1)

    yield from extend(suffixes[0], 0, 0)


def stretch(archive, start):
    rows = re.findall(r'a\((\d+)\)\s*=\s*(\d+)\s*from\s*\{([^}]*)\}', archive.read_text())
    for n_text, size_text, text in reversed(rows):
        n, size = int(n_text), int(size_text)
        if not start <= n <= 142:
            continue
        if size not in (57, 58):
            raise ValueError('this search expects archived sizes 57 or 58')
        points = tuple(int(x) - 1 for x in text.split(','))
        legal = 0
        examined = 0
        for mask in expansions(points, N - n):
            examined += 1
            if not free(mask):
                continue
            legal += 1
            possible = allowed_additions(mask)
            extras = [x for x in range(N) if possible & (1 << x)]
            for xs in combinations(extras, 59 - size):
                candidate = mask | sum(1 << x for x in xs)
                if free(candidate):
                    if candidate.bit_count() != 59:
                        raise ValueError('invalid candidate size')
                    print('zero-based witness', [x for x in range(N) if candidate >> x & 1])
                    return
        print(f'width {n}, {examined} completed gap patterns after prefix pruning, '
              f'{legal} four-free, no extension to 59', flush=True)


def decision(seed, edges, radius, milliseconds, random_seed):
    # A 59-point witness must contain both endpoints since r4(142)=58.
    clauses = ['(set-logic QF_FD)', f'(set-option :timeout {milliseconds})',
               f'(set-option :random-seed {random_seed})']
    clauses.extend(f'(declare-const x{i} Bool)' for i in range(N))
    clauses.extend('(assert (or ' + ' '.join(f'(not x{i})' for i in edge) + '))'
                   for edge in edges)
    clauses.extend(['(assert x0)', f'(assert x{N-1})'])
    outside = [x for x in range(N) if x not in seed]
    clauses.append(cardinality('at-most', radius, [f'(not x{i})' for i in seed]))
    clauses.append(cardinality('at-least', radius + 1, [f'x{i}' for i in outside]))
    clauses.extend(['(check-sat)', '(get-value (' + ' '.join(f'x{x}' for x in range(N)) + '))'])
    try:
        proc = subprocess.run(['z3', '-in'], input='\n'.join(clauses), text=True,
                              capture_output=True, timeout=milliseconds / 1000 + 10)
    except subprocess.TimeoutExpired:
        return 'timeout', None
    lines = proc.stdout.splitlines()
    if not lines or lines[0] not in {'sat', 'unsat', 'unknown'}:
        raise RuntimeError(proc.stdout + proc.stderr)
    if lines[0] != 'sat':
        return lines[0], None
    points = {int(x) for x in re.findall(r'\(x(\d+) true\)', proc.stdout)}
    if len(points) < 59 or any(all(x in points for x in edge) for edge in edges):
        raise ValueError('solver model failed the independent progression check')
    return 'sat', points


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--radius', type=int, default=5, help='last removal count to test')
    p.add_argument('--start', type=int, default=0, help='first removal count to test')
    p.add_argument('--timeout-ms', type=int, default=10000)
    p.add_argument('--random-seed', type=int, default=142)
    p.add_argument('--stretch', type=Path, metavar='ARCHIVE',
                   help='try all gap insertions in the specified Cariboni a-file')
    p.add_argument('--from-width', type=int, default=138)
    args = p.parse_args()
    if not 0 <= args.start <= args.radius < 58 or args.timeout_ms < 1:
        p.error('choose 0 <= start <= radius < 58 and a positive timeout')
    if args.stretch:
        if not 138 <= args.from_width <= 142:
            p.error('the supported stretch widths run from 138 through 142')
        stretch(args.stretch, args.from_width)
        return
    edges = four_progressions(N)
    candidates = seeds()
    for seed, label in candidates.items():
        if len(seed) != 58 or any(all(x in seed for x in e) for e in edges):
            raise ValueError(f'invalid seed {label}')
    print(f'{len(candidates)} seeds up to reflection, {len(edges)} progressions', flush=True)
    for r in range(args.start, args.radius + 1):
        outcomes = Counter()
        for seed, label in candidates.items():
            status, witness = decision(seed, edges, r, args.timeout_ms, args.random_seed)
            outcomes[status] += 1
            print(f'{r} {label} {status}', flush=True)
            if witness is not None:
                print('zero-based witness', sorted(witness), flush=True)
                return
        print(f'radius {r}: {dict(outcomes)}', flush=True)


if __name__ == '__main__':
    main()
