# A larger two-dimensional block for the three-term lower bound

28 November 2026. Put $A_* = 1/2-1/\sqrt{24}$. For the fixed three-term problem we obtain

$$
 r_3(N)\ \gg\ \frac{N}{(\log N)^{1/4}}
 \exp\!\left[-2\sqrt{\log(1/A_*)\,\log N}\right].
$$

All logarithms here are natural. Elsholtz, Hunter, Proske and Sauermann obtained $2\sqrt{\log(24/7)}\approx2.220039$ as the constant multiplying $\sqrt{\log N}$. Our bound gives $2\sqrt{\log(1/A_*)}\approx2.207093$. They asked whether a larger two-dimensional block satisfying their midpoint condition could improve the constant. Our block has limiting area $A_*\approx0.295876$, compared with their $7/24\approx0.291667$. It uses one transverse interval in its lower band and two antipodal intervals in its upper band. We use their level-set and torus-projection method, with the transfer given below. The upper bound for $r_3(N)$ remains a separate problem. [Published construction, Propositions 2.1–2.2 and Theorem 1.1](https://arxiv.org/html/2406.12290v1)

## The block

Represent the torus by $[0,1)^2$ with coordinates $(t,a)$. Fix $6/5\le v\le5/4$ and write $l(t)=1/2+v(t-1/3)$. On $0\le t<1/2$ take one open interval in $a$, centered at $3/8$, of width $b(t)=\min(1/2,l(t))$. On $1/2\le t<5/6$ take two open intervals, centered at $1/8$ and $5/8$, each of width $c(t)/2$, where

$$
 c(t)=\min\{1/2,\ 2v(t-1/3),\ 2v(5/6-t)\}.
$$

The two sloping bounds on $c$ equal $2l(t)-1$ and $1+v-2l(t)$, respectively. The intervals fit in the ordinary coordinate range. Call the first band low and the second high. For $0<\varepsilon<1/4$, remove the strip $1/2\le t<1/2+\varepsilon$, at a cost of at most $\varepsilon/2$ in area. Call the result $T_\varepsilon$. For each point put $u=a-c_*$, with $c_*$ the center of its own interval.

The low-band area is $1/4-v/18$, by subtracting the triangle before $t=1/3$ from the rectangle of width $1/2$. The high-band area is $1/6-1/(16v)-(1/2-v/3)^2/(4v)$. The descending boundary removes a triangle of height $1/2$ and base $1/(4v)$, and the ascending boundary removes a triangle of height $1/2-v/3$ and base $(1/2-v/3)/(2v)$. These triangles are disjoint in the stated range of slopes. Thus the area before trimming is

$$
 A(v)=\frac12-\frac{v}{12}-\frac{1}{8v}.
$$

It is maximized in this family at $v=\sqrt{3/2}$, giving $A_*$. Even the entirely rational choice $v=6/5$ gives area $71/240=7/24+1/240$.

## Midpoints on the torus

Take $x,y,z\in T_\varepsilon$ satisfying $x+z\equiv2y\pmod1$ in both coordinates. We first show $2t_y\le t_x+t_z$. An upward wrap must have $2t_y=t_x+t_z+1$. In particular $y$ is high. Both endpoints cannot be high, since that would give $t_y\ge1$. The affine function satisfies $l(t_x)+l(t_z)-2l(t_y)=-v$.

If both endpoints are low, their centers add to $3/4$ modulo one, while twice the center at $y$ is $1/4$ modulo one. Since $b(t)\le l(t)$ and $c(t)\le1+v-2l(t)$, we have $b(t_x)+b(t_z)+c(t_y)\le1$. Half this sum bounds the total allowed displacements. The intervals are open, so the distance $1/2$ between the center sums cannot be attained.

If $x$ is low and $z$ high, their centers add to $0$ or $1/2$ modulo one, at distance $1/4$ from twice the center at $y$. Now use $b(t_x)\le l(t_x)$, $c(t_z)/2\le l(t_z)-1/2$ and $c(t_y)\le1+v-2l(t_y)$. They give $b(t_x)+c(t_z)/2+c(t_y)\le1/2$. Half this sum bounds the total displacements, and the open intervals again rule out the congruence. Interchanging $x,z$ covers the other ordering.

Next suppose $2t_y=t_x+t_z$ and $|t_x-t_z|<\varepsilon$. The strip ensures the endpoints lie in the same band, as does their midpoint. In the low band the three displacements satisfy $|u|<1/4$. Their midpoint defect is an integer of absolute value less than one, so $u_x+u_z=2u_y$. In the high band, $|u|<1/8$. The displacement defect has absolute value less than $1/2$. It is a multiple of $1/2$ since the possible centers differ by $1/2$. It therefore vanishes. The endpoint centers must then coincide, since different endpoint centers give a half-integer center defect. In both bands $a_x-a_z=u_x-u_z$.

Define $f(t,a)=12\varepsilon^{-2}t^2+2u^2$, a measurable function in $[0,13\varepsilon^{-2}]$. For all the modular midpoints just considered,

$$
 f(x)+f(z)-2f(y)\ge(t_x-t_z)^2+(a_x-a_z)^2.                      \tag{1}
$$

In the close, unwrapped case the left side is exactly $6\varepsilon^{-2}(t_x-t_z)^2+(u_x-u_z)^2$. In the remaining cases $t_x^2+t_z^2-2t_y^2\ge\varepsilon^2/2$. This follows from the midpoint identity for $|t_x-t_z|\ge\varepsilon$ in the unwrapped case. For a downward wrap the ordinary midpoint is $t_y+1/2$ and the same difference is at least $1/2$. The first term of $f$ thus contributes at least six, while the transverse term contributes at least $-4(1/4)^2$ and the squared distance is at most two. This proves (1).

## A height with range linear in the inverse strip width

Put $\tau=1/2+\varepsilon/2$ and $g(t)=t+\max(0,t-\tau)$. The height

$$
 H(t,a)=2t^2+2u^2+(8/\varepsilon)g(t)
$$

also satisfies (1) and lies in $[0,20/\varepsilon]$. To see this, let $m=(t_x+t_z)/2$. We already proved $m\ge t_y$. Since $g$ is convex and has slopes at least one, the surplus $g(t_x)+g(t_z)-2g(t_y)$ is at least $2(m-t_y)$. For a downward wrap this is at least one. For an unwrapped midpoint with endpoints in different bands, order them with $t_x<1/2$ and $t_z\ge1/2+\varepsilon$. The surplus is $\min(\tau-t_x,t_z-\tau)\ge\varepsilon/2$. In both cases the last term contributes at least four. The time-square contribution is nonnegative, the transverse contribution is at least $-1/4$, and the squared endpoint distance is at most two. For an unwrapped midpoint with both endpoints in the same band, the midpoint is in that band and the transverse midpoint identity proved above holds regardless of $|t_x-t_z|$. The first two terms of $H$ already contribute the full squared distance.

## From block area to an integer set

Choose $v=\sqrt{3/2}$ and take $d$ large with $\varepsilon=1/d$. Under the uniform probability measure on $T_\varepsilon^d$, the $d$ heights $H$ are independent, each in $[0,20d]$. Their sum has variance at most $400d^3$. By Chebyshev's inequality at least three quarters of the mass lies in an interval of length $80d^{3/2}$. Divide this interval into buckets of length at most $\delta^2/4$, with $0<\delta<1$. One bucket gives a measurable $S\subset[0,1)^{2d}$ of measure at least $c A_*^d\delta^2/d^{3/2}$, since $(A_*-1/(2d))^d\gg A_*^d$. Summing (1) shows that the ordinary squared Euclidean distance between the endpoints of any modular midpoint triple in $S$ is at most $\delta^2/2$.

Set $\delta=\sqrt d\,N^{-1/(2d)}/4$. With the choice of $d$ below, $\delta$ tends to zero. For uniform $\theta\in(\mathbb R/\mathbb Z)^{2d}$, each $j\theta$ is uniform when $1\le j\le N$. The measure of the torus ball of radius $\delta$ is at most the Euclidean ball volume $\pi^d\delta^{2d}/d!$. Since $d!\ge(d/\mathrm e)^d$, the union of these $N$ events has measure at most $(\pi\mathrm e/16)^d<1$. Choose a $\theta$ for which all these multiples avoid the ball. For a uniform translation $w$, the mean number of $1\le i\le N$ with $i\theta+w\in S$ is $N\mu(S)$. At least one translation attains this mean. Those integers have no nonconstant three-term progression, since the positive difference $j$ of its endpoints would put $j\theta$ inside the ball. Hence

$$
 r_3(N)\gg N d^{-1/2}\exp[-d\log(1/A_*)-(\log N)/d].
$$

Taking $d$ to be a nearest integer to $\sqrt{\log N/\log(1/A_*)}$ proves the stated bound. Rounding $d$ alters the optimized exponent by $O(1/d)$.

## A finite-grid proof of the transfer

There is also a proof using finite sums after the two-dimensional block estimate. Fix $N$ sufficiently large, choose $d$ as above, and take any prime $p>2N$. In $G=(\mathbb Z/p\mathbb Z)^2$, represent residues by their multiples of $1/p$ in $[0,1)$. There is a translate of this grid with at least $p^2(A_*-1/(2d))$ points in $T_{1/d}$. Indeed, averaging the number over shifts in $[0,1/p)^2$ gives exactly $p^2\mu(T_{1/d})$. Fix such a shift. Adding the same shift to all three points preserves the midpoint relation. Pull back $H$ to the selected grid points and let $W(g)$ be the squared shortest Euclidean distance from $g/p$ to zero on the torus. The block inequality gives $W(z-x)\le H(x)+H(z)-2H(y)$ for every modular midpoint in the selection. Equivalently, one may obtain the required count without shift averaging. Each transverse interval contains its width times $p$ grid points up to an error of at most two. The sum over the $p$ time rows is a Riemann sum of a piecewise affine function with bounded total variation, uniformly in $d$, so the unshifted count is at least $p^2(A_*-1/(2d))-O(p)$.

Give the selected points the uniform distribution. The variance and bucket argument now produces a finite shell $B\subset G^d$ with $|B|/p^{2d}\gg A_*^d\delta^2/d^{3/2}$. Every midpoint in $B$ has endpoint difference in the ball $D=\{u:\sum_i W(u_i)<\delta^2\}$. To count $D$, choose the representative of each grid point nearest to zero in every coordinate. The interiors of the axis-aligned cubes of side $1/p$ centered at these representatives are disjoint. They lie in the ordinary $2d$-dimensional ball of radius $\delta+\sqrt{2d}/(2p)$, so

$$
 |D|/p^{2d}\le \frac{\pi^d}{d!}\left(\delta+\frac{\sqrt{2d}}{2p}\right)^{2d}.
$$

With $\delta=\sqrt d\,N^{-1/(2d)}/8$, the correction is at most $\delta$ for all sufficiently large $N$. Thus $(N-1)|D|/p^{2d}\le(\pi\mathrm e/16)^d<1$. Multiplication by $1\le j<N$ is injective in $G$. The finite projection theorem gives $r_3(N)\ge N|B|/p^{2d}$ and the same asymptotic lower bound. The kernel-checked theorem `product_shell_projection` performs the step from a single coordinate inequality and a shell to the ordinary integer Roth number. Either the grid-count estimate or shift averaging supplies the one-block count. [Formal theorem](../tools/erdos142/TorusTransfer.lean)

The same three-term-free sets give arbitrarily large equality examples for a sharp refinement of the team's finite extraction inequality. [Proof and examples](finite-progression-extraction.md)

Every two-dimensional block with strict midpoint convexity for distinct endpoints has area at most $19/49$. Two independent finite checks establish the seven-by-seven obstruction used in the proof. [Area obstruction](midpoint-block-obstruction.md)

## An improvement checked end to end in Lean

Set $a=\log(400/117)$. For every integer $N\ge2$ the kernel checks the explicit bound

$$
 r_3(N)\ge
 \frac{N\exp[-2\sqrt{a\log N}-a]}
 {2800001\,(1+\sqrt{(\log N)/a})}.
$$

Its exponent constant $2\sqrt{a}=2.2174675757\ldots$ is strictly less than $2\sqrt{\log(24/7)}=2.2200393522\ldots$. This proof rounds the geometry inwards to a mesh so that the entire argument, including the count, the projection and the logarithmic optimization, can be checked by the kernel. The bound at the top uses more of the polygon and has the smaller coefficient $2.2070934028\ldots$. [Analytic statement and strict comparison](../tools/erdos142/TorusAsymptotic.lean)

For the finite certificate use slope $6/5$, take the strip parameter $1/600$, and partition each axis into 600 equal intervals. On a time row $i<300$, take the $2r$ cells around transverse index 225, where $r=\min(150,\lfloor(600+12i)/20\rfloor)$. On rows $302\le i<500$, take $2r$ cells around each of indices 75 and 375, with $r$ the minimum of $75$, $\lfloor(12i-2400)/20\rfloor$ and $\lfloor(6000-12(i+1))/20\rfloor$. The interior of each selected cell belongs to the block. There are exactly 105,320 cells, giving area $2633/9000>117/400>7/24$. The verified count uses integer arithmetic in the kernel. [Grid geometry](../tools/erdos142/TorusGrid.lean) · [Count and inclusion of all selected cells](../tools/erdos142/TorusPacking.lean)

If $p=600L+1$ is prime, each open cell contains $L^2$ distinct points of the $p$-grid. Indeed, coordinate cell $i$ contains the grid indices $iL+1$ through $(i+1)L$. For $L\ge20$, the selected grid has density at least $117/400$. Bucket the sum of the $d$ heights across its entire range. A small difference in a bucket has each of its $2d$ scalar coordinates in a prescribed set of at most $2q+1$ residues. The projection theorem applied to every bucket and summed gives the finite bound. Taking a sufficiently large prime congruent to one modulo 600 and $q=\lfloor p/(4m)\rfloor$ yields, for all positive integers $m,N$ and all $d\ge0$ with $N\le m^{2d}$,

$$
 N\,117^d \le (700000dm^2+1)\,400^d\,r_3(N).
$$

Taking $d=\lceil\sqrt{\log N/a}\rceil$ and $m=\lceil\exp((\log N)/(2d))\rceil$ yields the displayed analytic inequality. [Finite product and projection](../tools/erdos142/TorusTransfer.lean) · [Eliminating the grid parameters](../tools/erdos142/TorusIntegerBound.lean)

From this repository, run `python3 tools/erdos142/check_torus_lean.py` after the ordinary Left to Solve setup. In a different checkout, pass `--project /path/to/formal-conjectures` for the pinned Lean 4.33.1 project. The script builds all six proof modules in a temporary directory and audits the axioms of the geometric, integer and analytic conclusions. [Replay script](../tools/erdos142/check_torus_lean.py)

## Verification

Lean 4.33.1 verifies (1) for both heights, using coordinates in units of $1/80$. The affine level has intercept $80(1/2-v/3)$ and slope $v$. Set $e=80\varepsilon$. The declaration `midpoint_height` uses $K=12/\varepsilon^2$, and `linear_gap_height` uses $K=640/\varepsilon$. Lean also checks the trapezoid-area algebra and the optimizing slope. The audits list only `propext`, `Classical.choice` and `Quot.sound`. For $v=6/5$, a separate checker integrates the five trapezoids exactly and rules out all 108 counterexample systems using Z3's linear-real-arithmetic solver. It also checks the second height using integer arithmetic on 287,656 modular midpoint triples across all 14 odd prime grids through 47. Run `python3 tools/erdos142/torus_block.py --max-prime 47` with the Python `z3-solver` package. The measure, concentration and volume arguments giving the displayed asymptotic lower bound are written proofs. [Lean geometry](../tools/erdos142/TorusBlock.lean) · [Independent checker](../tools/erdos142/torus_block.py)

A finite analog of the projection step is also kernel-checked. In a finite abelian group $G$, suppose $B$ is a shell whose modular midpoint triples have endpoint difference in a set $D$. If multiplication by $j$ is injective for each $1\le j<N$ and $(N-1)|D|<|G|$, the theorem proves $N|B|\le |G|r_3(N)$ for the ordinary integer Roth number. This applies in particular to a vector space over a prime field of characteristic greater than $N$. [Finite projection theorem](../tools/erdos142/TorusTransfer.lean)

## How much can variable band widths improve the area?

Take one open transverse arc for $0<t<1/2$ and two disjoint open transverse arcs with antipodal centers for $1/2<t<5/6$. Their centers may move measurably with $t$, and the two high widths may differ. Assume all the arcs have positive width almost everywhere in their time bands, the total width is at most $1/2$, and the untrimmed block excludes upward time wraps $2t_y=t_x+t_z+1$ for torus midpoints. Then its area is at most

$$
\frac{4734020618563}{16000000000000}=0.2958762886601875.
$$

The construction above reaches $1/2-1/\sqrt{24}$ in the limit. Thus moving the centers and changing the widths under these assumptions can improve the area by less than $0.00000044$. The width cap follows already if the block admits a strictly midpoint-convex height as in (1). On a fixed time fiber, more than $(p+1)/2$ points of a translated odd prime grid would put a distinct symmetric pair around every occupied point. A point of maximal height rules this out. Averaging the grid translation and taking $p$ to infinity bounds the fiber measure by $1/2$.

To prove the upper bound, divide the time coordinate into cells of length $1/240$. Write $a_i$ for the mean total width on cell $i$, with $0\le i<120$ low and $120\le i<200$ high. The area is $\sum_i a_i/240$. For indices $i\le j$ with $i$ low and $k=(240+i+j)/2$ a high integer index, couple the three times as $t_x=(i+u)/240$, $t_z=(j+u)/240$, $t_y=(k+u)/240$, where $0<u<1$. These times satisfy the upward wrap identically.

For two low endpoints of widths $b_x,b_z$, the distance from their center sum to the doubled high center is at most $1/2$. Doubling either antipodal midpoint center gives the same point. For each of the two midpoint arc widths $w_{m,y}$, the lack of a wrapped midpoint requires $b_x+b_z+2w_{m,y}\le1$. Averaging over the midpoint labels and integrating in $u$ gives $2a_i+2a_j+2a_k\le2$.

For a low endpoint and a high endpoint, the high endpoint label gives two antipodal center sums. Their distances to the doubled midpoint center add to $1/2$. The two inequalities for a particular midpoint label $m$ are $b_x+w_{e,z}+2w_{m,y}\le2\delta_e$ for the endpoint labels $e=1,2$. Adding these and then averaging over the two midpoint labels gives $2b_x+(w_{1,z}+w_{2,z})+2(w_{1,y}+w_{2,y})\le1$. Integration gives $2a_i+a_j+2a_k\le1$. Positivity almost everywhere ensures these implications hold on a common full-measure set of $u$.

A nonnegative combination of 122 of these inequalities proves the stated bound. Divide each saved integer weight by $10^{12}$. Where the resulting coefficient of $a_i$ is below one, use $a_i\le1/2$ to supply the difference. Nonnegativity of the widths handles coefficients above one. Summing the rational costs and dividing by 240 gives the displayed fraction. The candidate dual weights came from a linear program rounded upward. The certificate and its replay use exact integer arithmetic. Run `python3 tools/erdos142/check_band_profile_dual.py` from the repository root. [Dual coefficients](../tools/erdos142/band-profile-dual.json) · [Exact checker](../tools/erdos142/check_band_profile_dual.py)
