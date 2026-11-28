# A structural test for a loss on doubling

28 November 2026. Let $F(n)=r_3(n)$ and let $A\subset[0,n)$ have no nonconstant three-term progression. For odd $h>0$, form one edge for each support $\{x,y,z\}\subseteq A$ with $|x+z-2y|=h$. An edge has two or three vertices, since $y$ can equal an endpoint. Write $\nu_h(A)$ for the largest number of pairwise disjoint edges.

## A matching forced at every small odd shift

For every positive odd $h$,

$$
  2|A|\le F(2n)+F(h-1)+6\nu_h(A).
$$

Take a maximal matching and remove its vertices from $A$, at most $3\nu_h(A)$ rows. The remaining set $B$ has no offset edge. The set $2B\cup(2B+h)$ has $2|B|$ elements, since the parities are different. A three-term progression lying in one parity would give one in $B$. In any progression using both parities the endpoints have the same parity, and the midpoint equation in the original rows is exactly $x+z-2y=h$ or $-h$. Thus both copies fit as a progression-free set inside an interval of length $2n+h-1$. Partitioning at $2n$ gives the inequality. The Lean theorem constructs a matching witnessing the bound for the actual Roth number. [Kernel-checked proof](../tools/erdos142/OffsetMatching.lean)

In the other direction, each disjoint row edge supplies a disjoint nonconstant progression in $2A\cup(2A+h)$. Use the two even endpoints for a positive offset and the two odd endpoints for a negative one. Distinct row supports cannot collide because the two copies have different parities. Consequently the minimum number of individual points that must be deleted from this union to make it progression-free lies between $\nu_h(A)$ and $6\nu_h(A)$. This compares directly with the cost of a particular construction.

Suppose $2F(n)-F(2n)\ge\epsilon F(n)$ and $|A|\ge(1-\epsilon/8)F(n)$. Choose a fixed $m$ with $F(m)\ge4/\epsilon$. For every odd $h$ with $1\le h\le n/(2m)$, the product inequality gives $F(h-1)\le F(n)/F(m)$. Thus

$$
 \nu_h(A)\ge\frac{\epsilon}{12}F(n)
$$

**simultaneously for every such shift and every such set**. Conversely, finding one near-maximal $A$ with $|A|/F(n)\to1$ at each $n$ and one odd $h=o(n)$ with $\nu_h(A)=o(F(n))$ would prove $F(2n)/F(n)\to2$. This would settle a regularity question within the search for an asymptotic formula. [Half-radix product](scales-and-distribution.md)

For a set with small centered fourth Fourier mass, most shifts have linearly many disjoint offset equations. There is a quantitative bound on the number of candidate exceptional shifts. [Fourier-to-matching estimate](fourier-offset-matchings.md)

An explicit pair of lifted finite-field parabolas gives a matching at every shift in a growing range for sets with the correct leading logarithm of extremal density. [Construction and parameter bounds](parabola-offsets.md)

## Finite check

The exact search enumerates maximizing sets in increasing order, forbidding the future completion $2v-a$ whenever it selects a new point $v$ after $a$. Reflection preserves the matching problem. For each maximizing set it minimizes the maximum disjoint matching size over odd $1\le h\le\lfloor\sqrt n\rfloor$. The matching computation branches on the lowest remaining vertex, either omitting it or choosing one of its incident edges.

At $n=40$, every one of the 20 maximizing sets has size 15 and has minimum matching size five across those shifts. At $n=63$, the two maximizing sets have size 20, and their minimum is eight. Thus each of the four shifts $1,3,5,7$ forces at least eight individual deletions from the two-copy construction there. Direct subset enumeration and a separate search over disjoint edge unions reproduced all maximizing-set counts and matching values through $n=16$. These finite observations give no limit at increasing $n$. Run `python3 tools/erdos142/offset_matchings.py --max-n 63` from the repository root. [Exact search](../tools/erdos142/offset_matchings.py)
