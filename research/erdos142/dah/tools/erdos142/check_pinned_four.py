"""Exact pinned four-term counts on odd cycles and powers of the group of order five."""
from itertools import product


def bound(r, n):
    """Exclude the zero direction: r occupied off the pin, n possible off the pin."""
    return max(0, r-n//2, 3*r-2*n)


def odd_cycles(m):
    n = m-1
    inverse = pow(2, -1, m)
    reflected = [1 << ((-x) % m - 1) for x in range(1, m)]
    preimage = [1 << ((inverse*x) % m - 1) for x in range(1, m)]
    mask = neg_mask = double_mask = 0
    for step in range(1, 1 << n):
        # The next Gray code toggles the bit of the lowest set bit of step.
        bit = step & -step
        i = bit.bit_length()-1
        mask ^= bit
        neg_mask ^= reflected[i]
        double_mask ^= preimage[i]
        count = (mask & neg_mask & double_mask).bit_count()
        assert count >= bound(mask.bit_count(), n)
    return 1 << n


def weighted_cycles(m):
    n = m-1
    count = 0
    for weights in product(range(3), repeat=n):
        f = (0, *weights)  # actual weights are f/2
        p = sum(f[h]*f[-h]*f[2*h % m] for h in range(1, m))
        total = sum(f)
        assert p >= max(0, 4*total-4*n, 12*total-16*n)
        count += 1
    return count


def sharp_at_five(dimension):
    points = list(product(range(5), repeat=dimension))[1:]
    def mul(c, x):
        return tuple(c*y % 5 for y in x)

    lines = []
    visited = set()
    for h in points:
        if h not in visited:
            line = [mul(i, h) for i in (1, 2, 4, 3)]
            lines.append(line)
            visited.update(line)
    order = [x for line in lines for x in line[:2]]
    order.extend(line[2] for line in lines)
    order.extend(line[3] for line in lines)
    assert len(set(order)) == len(points)
    selected = set()
    for r in range(len(points)+1):
        p = sum(mul(-1, h) in selected and mul(2, h) in selected for h in selected)
        assert p == bound(r, len(points))
        if r < len(points):
            selected.add(order[r])
    return len(points)+1


def failure_count_on_cycles(m):
    """Check the ranked deletion bound for the ordinary representatives."""
    directions = [[(a+j*h) % m for j in range(4)]
                  for a in range(m) for h in range(1, m)]
    bad = [sum(1 << i for i in set(word)) for word in directions
           if any(x+z != 2*y for x,y,z in zip(word,word[1:],word[2:]))]
    n = m-1
    for mask in range(1 << m):
        a = mask.bit_count()
        lower = 2*sum(bound(j, n) for j in range(a))
        count = sum((mask & edge) == edge for edge in bad)
        assert count >= lower
    return 1 << m


if __name__ == '__main__':
    print('Indicator configurations with the pin at zero:',
          sum(odd_cycles(m) for m in range(3, 22, 2)))
    print('Three-valued weight configurations:',
          sum(weighted_cycles(m) for m in range(3, 12, 2)))
    print('Sharp pinned counts at all sizes in dimensions 1–4 over F5:',
          sum(sharp_at_five(d) for d in range(1, 5)))
    # Orders prime to six keep four vertices distinct for each nonzero direction.
    print('Subsets tested for the global failure count:',
          sum(failure_count_on_cycles(m) for m in (5, 7, 11, 13)))
