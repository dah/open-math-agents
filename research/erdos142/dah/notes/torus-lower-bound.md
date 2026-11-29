# A larger two-dimensional block for the three-term lower bound

28–29 November 2026. Put $A_* = 1/2-1/\sqrt{24}$. For the fixed three-term problem we obtain

$$
 r_3(N)\ \gg\ N(\log N)^{1/4}
 \exp\!\left[-2\sqrt{\log(1/A_*)\,\log N}\right].
$$

All logarithms here are natural. Elsholtz, Hunter, Proske and Sauermann obtained $2\sqrt{\log(24/7)}\approx2.220039$ as the constant multiplying $\sqrt{\log N}$. Our bound gives $2\sqrt{\log(1/A_*)}\approx2.207093$. They asked whether a larger two-dimensional block satisfying their midpoint condition could improve the constant. Our block has limiting area $A_*\approx0.295876$, compared with their $7/24\approx0.291667$. It uses one transverse interval in its lower band and two antipodal intervals in its upper band. We use their level-set and torus-projection method, with the transfer given below. The upper bound for $r_3(N)$ remains a separate problem. [Published construction, Propositions 2.1–2.2 and Theorem 1.1](https://arxiv.org/html/2406.12290v1)

Two higher-dimensional constructions exceed the area limit for this entire two-band family after normalizing by dimension. The six-dimensional block gives the smaller coefficient $2.2069811754$. [Constructions and exact constants](torus-product-improvement.md#six-dimensions-using-one-inverse-sheet)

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

## A bounded height on the untrimmed block

29 November 2026. Use the full block $U$ with $v=\sqrt{3/2}$, including high times from $1/2$ onwards. For transverse displacement $u$ in its own interval put

$$
 F(t,u)=8t^2+(t-1/2)^2u^2.
$$

This height lies in $[0,9]$. For every modular midpoint $x+z=2y$ of points in $U$ it satisfies

$$
 (t_x-t_z)^2+(t_x-1/2)^2(a_x-a_z)^2
 \ \le\ 8\big(F(x)+F(z)-2F(y)\big).                                      \tag{2}
$$

For an unwrapped triple on one band, the transverse displacements have ordinary midpoint $u_y$, and the endpoint centers coincide. Write the endpoint times as $1/2+m-h,1/2+m+h$ and their displacements as $n-b,n+b$. The exact height surplus is

$$
 (mb+4nh)^2 + m^2b^2 +(16-14n^2)h^2+2h^2b^2.
$$

Here $|n|\le1/4$, and $m^2b^2+2h^2b^2\ge(m-h)^2b^2/2$ by completing the square. This proves (2). For an unwrapped triple with endpoints in different bands, put $D=|t_x-t_z|$. Then $|t_y-1/2|\le D/2$ and $|t_x-1/2|\le D$. The time-square surplus is $4D^2$ and the adverse contribution from the midpoint is at most $D^2/32$, whereas the left side of (2) is at most $2D^2$. For a downward wrap, $t_x^2+t_z^2-2t_y^2\ge1/2$, the adverse transverse contribution is at most $1/32$, and the left side is at most $5/4$. The upward wrap is excluded by the same affine inequalities as before, independently of the strip.

**Projection with variable transverse weights.** Choose $x$ uniformly in $U$. For $w(x)=|t_x-1/2|>0$ put $b(x)=\lceil\log_2(1/w(x))\rceil$. The level $w=0$ has measure zero. Since the fiber width is at most one and $A_*>0.29$,

$$
 \mathbb E b(x)\le 1+A_*^{-1}\int_0^1-\log_2|t-1/2|\,dt
 =1+(1+1/\log 2)/A_*<10.
$$

On $U^d$, Markov's inequality puts at least three quarters of the mass in $\sum_i b(x_i)\le40d$. Independence and the height bound imply $\operatorname{Var}(\sum_i F(x_i))\le81d$. Chebyshev's inequality puts at least three quarters of the mass in an interval of length $36\sqrt d$. Intersect the two events and divide that interval into buckets of length at most $\delta^2/16$, for $0<\delta<1$. Some bucket gives a measurable shell $S$ with

$$
 \mu(S)\gg A_*^d\,\delta^2/\sqrt d.
$$

If $x,y,z\in S$ form a modular midpoint, sum (2) over coordinates and use $2^{-b(x_i)}\le w(x_i)$. Writing $\|\,\cdot\,\|$ for distance to the nearest integer, the difference $z-x$ belongs to one of the sets

$$
 E_{\mathbf b}=
 \left\{(p_i,q_i)_{i=1}^d:\sum_i\big(\|p_i\|^2+
              2^{-2b_i}\|q_i\|^2\big)\le\delta^2\right\},
 \qquad \sum_i b_i\le40d,\quad b_i\in\mathbb Z_{\ge0}.
$$

There are $\binom{41d}{d}\le2^{41d}$ possible weight vectors. Use nearest representatives of the torus coordinates. The Euclidean ellipsoid bounds the measure of $E_{\mathbf b}$ by $2^{\sum b_i}\pi^d\delta^{2d}/d!$. Thus the union $E$ has measure at most $(2^{81}\pi\mathrm e\,\delta^2/d)^d$. Set $\delta=2^{-43}\sqrt d\,N^{-1/(2d)}$. Then $N\mu(E)\le(\pi\mathrm e/32)^d<1$. There exists a torus direction $\theta$ for which $j\theta\notin E$ for every $1\le j\le N$, since each $j\theta$ is uniform for uniform $\theta$.

An averaged translation of $S$ now selects at least $N\mu(S)$ integers from $[N]$. A three-term progression among them would put its positive endpoint difference times $\theta$ in $E$. Consequently

$$
 r_3(N)\gg N\sqrt d\,\exp[-d\log(1/A_*)-(\log N)/d].
$$

Taking $d$ to be a nearest integer to $\sqrt{\log N/\log(1/A_*)}$ gives $\delta<1$ for all sufficiently large $N$ and proves the bound at the top. The gain of $(\log N)^{1/2}$ over the trimmed argument below comes from bounded height and the finite mean of the logarithm of the transverse weight. Lean 4.33.1 checks (2) and the bound $0\le F\le9$ on every point of the block. The concentration, ellipsoid count and projection above are written proofs. [Kernel-checked height and midpoint inequality](../tools/erdos142/TorusWeighted.lean) · [Replay and axiom audit](../tools/erdos142/check_torus_lean.py)

## Projection using the trimmed block

Choose $v=\sqrt{3/2}$ and take $d$ large with $\varepsilon=1/d$. Under the uniform probability measure on $T_\varepsilon^d$, the $d$ heights $H$ are independent, each in $[0,20d]$. Their sum has variance at most $400d^3$. By Chebyshev's inequality at least three quarters of the mass lies in an interval of length $80d^{3/2}$. Divide this interval into buckets of length at most $\delta^2/4$, with $0<\delta<1$. One bucket gives a measurable $S\subset[0,1)^{2d}$ of measure at least $c A_*^d\delta^2/d^{3/2}$, since $(A_*-1/(2d))^d\gg A_*^d$. Summing (1) shows that the ordinary squared Euclidean distance between the endpoints of any modular midpoint triple in $S$ is at most $\delta^2/2$.

Set $\delta=\sqrt d\,N^{-1/(2d)}/4$. With the choice of $d$ below, $\delta$ tends to zero. For uniform $\theta\in(\mathbb R/\mathbb Z)^{2d}$, each $j\theta$ is uniform when $1\le j\le N$. The measure of the torus ball of radius $\delta$ is at most the Euclidean ball volume $\pi^d\delta^{2d}/d!$. Since $d!\ge(d/\mathrm e)^d$, the union of these $N$ events has measure at most $(\pi\mathrm e/16)^d<1$. Choose a $\theta$ for which all these multiples avoid the ball. For a uniform translation $w$, the mean number of $1\le i\le N$ with $i\theta+w\in S$ is $N\mu(S)$. At least one translation attains this mean. Those integers have no nonconstant three-term progression, since the positive difference $j$ of its endpoints would put $j\theta$ inside the ball. Hence

$$
 r_3(N)\gg N d^{-1/2}\exp[-d\log(1/A_*)-(\log N)/d].
$$

Taking $d$ to be a nearest integer to $\sqrt{\log N/\log(1/A_*)}$ gives the trimmed bound with the factor $(\log N)^{-1/4}$. Rounding $d$ alters the optimized exponent by $O(1/d)$.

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

From this repository, run `python3 tools/erdos142/check_torus_lean.py` after the ordinary Left to Solve setup. In a different checkout, pass `--project /path/to/formal-conjectures` for the pinned Lean 4.33.1 project. The script builds the proof modules in a temporary directory and audits the axioms of the geometric, integer and analytic conclusions. [Replay script](../tools/erdos142/check_torus_lean.py)

## Verification

Lean 4.33.1 verifies (1) for both heights, using coordinates in units of $1/80$. The affine level has intercept $80(1/2-v/3)$ and slope $v$. Set $e=80\varepsilon$. The declaration `midpoint_height` uses $K=12/\varepsilon^2$, and `linear_gap_height` uses $K=640/\varepsilon$. Lean also checks the trapezoid-area algebra and the optimizing slope. The audits list only `propext`, `Classical.choice` and `Quot.sound`. For $v=6/5$, a separate checker integrates the five trapezoids exactly and rules out all 108 counterexample systems using Z3's linear-real-arithmetic solver. It also checks the second height using integer arithmetic on 287,656 modular midpoint triples across all 14 odd prime grids through 47. Run `python3 tools/erdos142/torus_block.py --max-prime 47` with the Python `z3-solver` package. The measure, concentration and volume arguments giving the displayed asymptotic lower bound are written proofs. [Lean geometry](../tools/erdos142/TorusBlock.lean) · [Independent checker](../tools/erdos142/torus_block.py)

A finite analog of the projection step is also kernel-checked. In a finite abelian group $G$, suppose $B$ is a shell whose modular midpoint triples have endpoint difference in a set $D$. If multiplication by $j$ is injective for each $1\le j<N$ and $(N-1)|D|<|G|$, the theorem proves $N|B|\le |G|r_3(N)$ for the ordinary integer Roth number. This applies in particular to a vector space over a prime field of characteristic greater than $N$. [Finite projection theorem](../tools/erdos142/TorusTransfer.lean)

## How much can two consecutive bands improve the area?

On the first time band take one open transverse arc. On the immediately following band take two disjoint open transverse arcs with antipodal centers. The times where the bands start, switch, and end may all vary within a single period. The transverse centers may move measurably, and the two high arc widths may differ. Assume every arc has positive width almost everywhere on its band, each fiber has total width at most $1/2$, and the block excludes every upward time wrap $2t_y=t_x+t_z+1$ for a torus midpoint. Its area satisfies

$$
\mu(T)\le\frac{11835051546413}{40000000000000}=0.295876288660325.
$$

The construction above attains $1/2-1/\sqrt{24}$ in the limit. The gap is less than $0.00000044$. The width cap is automatic for a height satisfying (1). On a fixed time fiber, more than $(p+1)/2$ points of a translated odd prime grid would put a nonconstant symmetric pair around every occupied point. A point of maximal height precludes this. Averaging the translation and taking arbitrarily large primes gives the cap.

**Geometric inequalities.** Translate the occupied time interval to start at zero, without moving any occupied time across the cut. For an even integer $n$, sample time $t_i=(i+u)/n$ with common offset $0<u<1$. For almost every $u$, the occupied sample consists of $s$ single-arc fibers and then $h$ double-arc fibers, all with positive widths. Write $a_i$ for the total width and $p_i=1$ or 2 for the number of arcs. When $i\le j$ and $m=(n+i+j)/2$ is an occupied integer index, these three times satisfy the upward wrap exactly.

Fix endpoint arc labels and a midpoint arc label. Write $\delta$ for the circle distance between the endpoint center sum and the doubled midpoint center. The endpoint widths plus twice the midpoint arc width must be at most $2\delta$, since the open arcs otherwise permit the wrapped midpoint. Doubling either of two antipodal centers gives the same point. If the two endpoint fibers are single, $\delta\le1/2$. If either endpoint is double, its two equally weighted labels give antipodal center sums, whose distances to any one target add to $1/2$. Averaging over all arc labels gives

$$
\frac{2a_i}{p_i}+\frac{2a_j}{p_j}+\frac{4a_m}{p_m}
\;\le\;
\begin{cases}
2,&p_i=p_j=1,\\
1,&\text{otherwise}.
\end{cases}
$$

**Exact certificate.** Each saved nonnegative linear combination uses the displayed inequalities. Where the coefficient of $a_i$ in the combination is below one, use $a_i\le1/2$ to supply the difference. Nonnegativity handles coefficients above one. Dividing the total cost by $n$ bounds the sampled sum $\sum a_i/n$.

There are two additional elementary ways to reuse a bound. Deleting the first single sample or the last double sample costs at most $1/(2n)$ in the normalized sum. After the first deletion, decrementing all three indices by one preserves $2m=n+i+j$. Also, the 240-point sample splits into five disjoint 48-point samples by residue class modulo five. For indices in the same class $r$, substituting $i=5i'+r$, $j=5j'+r$, and $m=5m'+r$ gives $2m'=48+i'+j'$. Averaging five valid coarse bounds gives a fine bound.

The exact checker combines 275 dual certificates on the coarse grid with 199 on the fine grid. All 29161 choices of $(s,h)$ with $s+h\le240$ obey the displayed bound. Integrating in $u$ turns the normalized sample sum into area, including when neither band boundary lies on a grid line. Linear programming produced the weights; their verification uses rational arithmetic. Run `python3 tools/erdos142/check_moving_band_duals.py`. [Integer coefficients in compressed JSON](../tools/erdos142/moving-band-duals.json.xz) · [Exact replay](../tools/erdos142/check_moving_band_duals.py)

For the particular supports $[0,1/2)$ and $[1/2,5/6)$ there is also a shorter, human-readable certificate using 122 inequalities on a single grid. Its upper bound is $4734020618563/16000000000000$. Run `python3 tools/erdos142/check_band_profile_dual.py`. [122 coefficients](../tools/erdos142/band-profile-dual.json) · [Short checker](../tools/erdos142/check_band_profile_dual.py)

## Why an additional time slab fails for this block

29 November 2026. Let $U=T_\varepsilon$ be the block above with $6/5\le v\le5/4$ and $0<\varepsilon<1/6$. Its sumset $U+U$ has full Haar measure in the two-dimensional torus.

Write $r$ for the time coordinate of a sum. If $0<r<1/3$, choose a low time $s$ with $1/3<s<1/2$ and high time $1+r-s$ strictly between $1/2+\varepsilon$ and $5/6$. Such $s$ exists since $r<1/3$ and $\varepsilon<1/6$. The low transverse arc has width $1/2$. Adding either of the two high arcs produces two antipodal intervals, each of length greater than $1/2$. They cover the transverse circle.

For $1/3\le r<2/3$, add two low fibers at $r/2$ and two high fibers at $(1+r)/2$. The low sums contain the open arc of radius $b(r/2)$ about $3/4$. The high sums contain the open arc of radius $c((1+r)/2)/2$ about $1/4$. The descending branch of $c$ applies here, so these radii sum to $1/2$. The two arcs cover the circle up to their boundary points. For $2/3\le r<1$, two low fibers at $r/2$ already have width $1/2$ apiece and cover the circle up to a point. Integration proves the claim.

In particular, consider a three-dimensional block with time $t$ and transverse fibers $A_t\subset\mathbb T^2$. If upward time wraps are forbidden, then $2A_{t+1/2}$ is disjoint from $A_t+A_t$ for $0<t<1/2$. Whenever $A_t$ is a translate or torus automorphic image of $U$, its sumset has full measure, forcing $A_{t+1/2}$ to have measure zero by measure preservation of doubling. Thus stacking copies of this block over the low half of a new time coordinate leaves zero area in the high fibers. This identifies why the extra-residue mechanism that improved the finite integer product requires different transverse blocks here. [Finite product construction](zero-fiber-extension.md)

Every torus point can also occur as an endpoint $2y-x$ with $x,y\in U$. Choose the time of $y$ in $(1/3,1/2)$, where the transverse interval has width $1/2$. Its doubled image misses just one transverse point. Subtracting any fixed positive-width transverse fiber at $x$ therefore covers the entire transverse circle. Taking the time of $x$ in $(0,1/2)$ gives the real time range $(1/6,1)$ for $2y-x$. Taking it in $(1/2+\varepsilon,5/6)$ gives $(-1/6,1/2-\varepsilon)$. Together these cover every time modulo one. Hence almost every point proposed for adding to $U$ occurs both as a midpoint and as an endpoint of old pairs. Any height extending the old height must satisfy both resulting inequalities.
