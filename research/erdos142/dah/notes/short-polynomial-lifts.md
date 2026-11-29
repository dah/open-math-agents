# Polynomial circle lifts near the classical interval width

Allowing an alternating component in the last shell gives smaller coefficients at eight and fourteen through sixteen terms. [Parity-corrected shell](parity-terminal-shell.md)

For a circle progression of polynomial degree $D$, Rankin’s usual real-coordinate construction uses an interval of measure $2^{-D}$. At every length $k\ge 3D+2$ there is a scalar circle coordinate lifting all degrees up to $D$ on a domain of strictly larger measure. The result includes $D=1$, $k=5$ and $D=2$, $k=8$. The quantitative two-grid estimate gives a different improvement when $k$ is large compared with $D$. [Definition and integer transfer](polynomial-circle-lifts.md)

For small fixed lengths the following explicit domains improve the coefficient $C$ in

$$
 r_k(N)\gg_k N(\log N)^{1/(2n)}\exp[-C(\log N)^{1/n}],
 \qquad n=\lceil\log_2 k\rceil .
$$

| Length | Degree-two measure | Coefficient $C$, rounded |
| --- | ---: | ---: |
| 8 | $31/120$ | $4.01218047$ |
| 9 through 11 | $19/72$ | $7.44195076$ |
| 12 and 13 | $13/48$ | $7.40540707$ |
| 14 through 16 | $7/24$ | $7.29806222$ |

The preceding coefficients at eight and at nine through sixteen were respectively $4.044322$ and $7.516334$. The table uses the same outer linear domains of measures $9/14$ and $2/3$ respectively. At nine through sixteen it also uses the classical degree-four interval of measure $1/16$. The exact coefficients come from substituting these measures in the product formula. [Outer linear lifts](long-torus-lower-bound.md#three-interval-certificates-over-the-real-circle) · [Coefficient formula](polynomial-circle-lifts.md#optimizing-all-stages)

## Enlarging one side of one arc

Fix $D\ge1$, $k\ge3D+2$ and $r=2^{-(D+1)}$. Choose $b=\operatorname{lcm}(1,\ldots,k)^D$. Measure coordinates on a circle of circumference $b$. Around each integer residue $c\bmod b$ take the open interval $c+(-r,r)$. At $c=0$ replace its upper endpoint $r$ by $r+\epsilon$. For a point in chart $c$, let $u$ be its signed displacement from $c$. A small fixed positive $\epsilon$ makes this a lift with normalized measure $2r+\epsilon/b$.

Suppose instead there are counterexamples for a sequence $\epsilon\downarrow0$. For an input polynomial of degree $e\le D$, the order-$(e+1)$ differences of the displacements are integers. For $e<D$ their absolute value is less than $2^{e+1}(r+\epsilon)<1$ for all sufficiently small $\epsilon$. Thus only $e=D$ needs consideration. Pass to a subsequence with fixed chart labels and a fixed index at which the order-$(D+1)$ difference is a nonzero integer. The displacements have a simultaneous limit in $[-r,r]^k$. The limiting nonzero difference has absolute value at most $2^{D+1}r=1$. Equality forces the $D+2$ entries of this window to alternate between the two endpoints. The alternation extends to the entire sequence. Indeed the next term is determined modulo one by the previous $D+1$ terms, the alternating sequence itself has integer order-$(D+1)$ differences, and the interval $[-r,r]$ contains at most one representative of a given circle value. The same recurrence works backwards. Denote the resulting sequence by $\sigma_j=\pm(-1)^jr$.

The limiting normalized points $(c_j+\sigma_j)/b\bmod1$ still form a modular polynomial of degree at most $D$. Their order-$(D+1)$ differences vanish modulo one by continuity, and Newton interpolation from the first $D+1$ points gives a real polynomial $P$ with these values modulo one. There are at most $D$ indices with $c_j=0$ and $\sigma_j=+r$. Otherwise $P-r/b$ takes integer values at $D+1$ distinct indices in $[0,k-1]$. Multiplication by $b$ clears every Lagrange denominator from those nodes, so $bP(j)\equiv r\bmod1$ at every integer. At a negative endpoint its residue is $-r$, a contradiction.

For the approximating progressions, the order-$(D+1)$ differences of $u-\sigma$ are integers tending to zero, hence are all zero eventually. Each such sequence $u_j-\sigma_j$ therefore agrees with a real polynomial of degree at most $D$. At an unexpanded upper endpoint its value is strictly negative. At every lower endpoint its value is strictly positive. Delete the at most $D$ indices with expanded upper endpoints. One deletion from an alternating sign sequence reduces the number of alternating runs by at most two, so at least $k-2D\ge D+2$ runs remain. The difference polynomial has opposite nonzero signs on successive selected runs. It would have at least $D+1$ distinct real zeros, which is impossible. This proves the strict improvement. Adding $1/2$ to the displacement gives the coordinate $\{bt+1/2\}$ in normalized circle units. Translating the domain by $1/(2b)$ gives exactly the coordinate $\{bt\}$ used in the shell transfer.

## Four certified quadratic domains

Use a circle of integer circumference $b$ and signed displacements as above. All arcs except chart zero have radius $1/8$. The special arc has the following larger radius on both sides.

| $k$ | $b$ | Special radius | Nonzero feasible offset sequences at the largest radius | Labeled cases excluded |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 12 | $7/40$ | 8 | 13824 |
| 9 | 12 | $5/24$ | 18 | 31104 |
| 12 | 8 | $5/24$ | 18 | 9216 |
| 14 | 4 | $5/24$ | 18 | 1152 |

For a modular quadratic with chart labels $c_j$, choose integers $w_0=w_1=w_2=0$ and $\Delta^3 w_j=\Delta^3 u_j$. The right side is an integer because $\Delta^3(c+u)$ is a multiple of $b$. Thus $u_j=w_j+Q(j)$ for some real quadratic $Q$, and $c_j+w_j$ is quadratic modulo $b$. Given $w$ and the first three labels there is exactly one possible label sequence. In all four domains $|\Delta^3u_j|<8(5/24)<2$, so $w$ can be generated recursively with just the three possible integer third differences $-1,0,1$.

For four ordered indices $i_0<i_1<i_2<i_3$, take the unique primitive integer vector $(a_0,a_1,a_2,a_3)$ proportional to $1/\prod_{s\ne t}(i_t-i_s)$ with $a_3>0$. It annihilates the values of every real quadratic at these nodes. If the arc at index $i$ has radius $r_i$, a necessary condition is therefore

$$
 \left|\sum_{t=0}^3a_t w_{i_t}\right|
       <\sum_{t=0}^3|a_t|r_{i_t}.
$$

In fact these constraints over all four-node subsets suffice. On any four nodes, the evaluation vectors of quadratics form the hyperplane orthogonal to $a$. It intersects the open product of permitted intervals exactly when this inequality holds. The strips in the three real polynomial coefficients are convex, so Helly’s theorem gives a simultaneous solution when every four strips intersect. Only necessity is required when excluding cases.

The checker first generates offset prefixes using the largest radius in every chart, testing all four-node constraints ending at the newest index. For every surviving nonzero offset word it tries all $b^3$ initial chart triples. A four-node inequality fails in every labeled case in the table, so the only realizable word is $w=0$ and the displacements are an ordinary quadratic. For a linear input the second displacement differences are integers of absolute value $<4(5/24)<1$, and vanish. Constants lift directly. Overlapping windows extend each construction to every longer length. [Exact integer checker](../tools/erdos142/check_quadratic_arcs.py)

Run `python3 tools/erdos142/check_quadratic_arcs.py` from the repository root. The test covers all real starting points, first differences and accelerations through the four-node inequalities. An independent mixed-integer solver also checks the circle recurrence directly, using chart integers, real displacements and their bounded integer third differences. [Independent Z3 check](../tools/erdos142/check_quadratic_arcs_z3.py)
