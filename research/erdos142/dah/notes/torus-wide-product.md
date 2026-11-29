# An eight-dimensional lower bound for three-term progressions

A later six-dimensional construction lowers the coefficient to $2.201832775868$. [Curved time intervals](curved-three-term-block.md)

For the ordinary integer interval, this construction gives

$$
 r_3(N)\gg N(\log N)^{1/4}\exp\!\left[-2\sqrt{\log(1/A)\log N}\right],
 \qquad 0.29658747328<A<0.29658747329.
$$

The coefficient of $\sqrt{\log N}$ is $2.204915494566\ldots$. The previous six-dimensional construction gave $2.20698117536\ldots$. The change uses the full width of the high band and two choices of a low inverse image. [Six-dimensional construction and projection theorem](torus-product-improvement.md#six-dimensions-using-one-inverse-sheet) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/html/2406.12290v1)

## The two parts

Use four copies of the two-dimensional block $U$ with slope $v=21/17$ and area $a=1/2-v/12-1/(8v)=845/2856$. Its time coordinate satisfies $0\le t<5/6$. In each ordinary pair write $s=5/6-t$. Use the constants

$$
 I_1=(1/9,5/9),\qquad I_2=I_3=I_4=(3/26,8/13),\qquad
 c=(10/9,1,1,1),\qquad R=12/7.
$$

Put $H_i=\sup I_i$. From $U^4$ delete the points with $s_i\le H_i$ for every $i$ and $\sum_i c_i s_i\le R/2$. Call the remaining ordinary part $P$. [Definition of the two-dimensional block](torus-lower-bound.md#the-block)

For the other part $Q$, write the double of pair $i$ on the unit torus in ordinary coordinates as $(r_i,1/4+d_i)$. Define $h_i=2/3-r_i$ and require

$$
 h_i\in I_i,\qquad 2|d_i|<w(h_i):=\min\{1/2,vh_i,v(1-h_i)\},\qquad
 \sum_i c_i h_i\le R.
$$

Use every inverse sheet on the last three pairs. In the first put

$$
 p=h_1/2+d_1/v,\qquad q=h_1/2-d_1/v,\qquad
 B=11,\qquad \rho=101/100,\qquad \eta=10^{-8}.
$$

Both $p$ and $q$ are positive. Require $q\ge\eta$ and $q\le Bp$ on every marker. The first time is $r_1/2=1/3-h_1/2$. Always allow the first ordinate $1/8+d_1/2$. Also allow $5/8+d_1/2$ when $q\ge\rho Bp/2$. These two ordinates are respectively below and above the ordinary interval at this time. Indeed its edges are $1/8+vh_1/4$ and $5/8-vh_1/4$, and $|d_1|<vh_1/2$. Thus $Q$ and $P$ are disjoint.

## Which progressions can cross between the two parts

Suppose ordinary endpoints $x,z$ in $U$ add to $(r,1/4+d)$ in one pair with the indicated width. The point $y'=(5/6-h/2,1/8+d/2)$ is in the ordinary high band because its allowed transverse radius is $w(h)/4$. It satisfies $2y'=x+z$ on the torus. The no-upward-wrap inequality gives $t_x+t_z\ge2t_{y'}=1+r$. The time congruence and $t_x+t_z<5/3$ give equality, so $s_x+s_z=h$. In particular, two endpoints in $P$ cannot have their midpoint in $Q$. In each coordinate their positive deficits are bounded by $h_i<H_i$, and their weighted sums add to at most $R$. At least one of the two endpoints would have been deleted. [No-upward-wrap proof](torus-lower-bound.md#midpoints-on-the-torus)

Suppose $y\in Q$ is the midpoint of $x\in P$ and $z\in Q$. The first time of $x$ is congruent to $T=1/3-h_y+h_z/2$. The interval $I_1$ puts $-1/6<T<1/2$. A negative value would wrap above $5/6$, outside $U$. Thus $x$ is low with time $T$.

If $z$ uses the lower ordinate, the first ordinate of $x$ equals $1/8+d_y-d_z/2$. This expression lies in $(-1/4,1/2)$ and any negative value would wrap above $3/4$, outside $U$. The affine lower bound on the ordinary low interval at time $T$ yields
$$
 d_y-d_z/2> v(h_y-h_z/2)/2,\qquad q_z>2q_y.
$$
If $z$ uses the upper ordinate, the representative for $x$ is $5/8+d_y-d_z/2\in(1/4,1)$. The affine upper bound gives
$$
 d_y-d_z/2< -v(h_y-h_z/2)/2,\qquad p_z>2p_y.
$$
The upper-sheet restrictions give $q_z\ge\rho Bp_z/2>\rho Bp_y\ge\rho q_y$. In either case $q_z>\rho q_y$. Lean checks the high lift, the additive deficit identity, and both edge inequalities with arbitrary displacements satisfying the stated bounds. [Lean declarations](../tools/erdos142/TorusWider.lean)

## A bounded height

Use the sum of the four ordinary heights on $P$, in $[0,36]$. On $Q$ take
$$
 G=200(q/\eta)^{100}+\sum_{i=1}^4\big[r_i^2+(1/4+d_i)^2\big].
$$
This function is bounded since $q\le h_1<5/9$. Assign weight one to all coordinates on $Q$. Keep the ordinary time weight one and transverse weight $|t_i-1/2|$ on $P$.

For a three-term progression contained in $Q$, the doubled points are ordinary midpoints in all eight coordinates. Each coordinate interval has length at most $1/2$ and is open. The square terms supply half the sum of the squared ordinary endpoint differences. The function $q$ is affine there, so its hundredth power adds nonnegative surplus. For a midpoint in $Q$ with one ordinary endpoint, the penalty surplus is greater than $200(\rho^{100}-2)>100$, and the other midpoint terms cost at most 16. For a midpoint in $P$ with a marker endpoint the surplus is at least $200-72$. Three ordinary points satisfy the established inequality in each pair. Consequently
$$
 \sum_{j=1}^8 w_j(x)^2\|2(z_j-x_j)\|^2\le32\,[G(x)+G(z)-2G(y)]
$$
throughout the union. The weighted ellipsoid projection applies because each $-\log w_j$ is integrable. It gives the announced integer bound with $A=\mu(P\cup Q)^{1/4}$. [Bounded ordinary height](torus-lower-bound.md#a-bounded-height-on-the-untrimmed-block) · [Product-shell projection](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

## Exact measure

For the ordinary part the transverse width at deficit $s$ is
$$
 n(s)=\begin{cases}
 \min(1/2,2vs,v(1-2s)),&0<s<1/3,\\
 \min(1/2,1/2+v(1/2-s)),&1/3<s<5/6.
 \end{cases}
$$
The deletion volume $D$ integrates $\prod_i n(s_i)$ on $0<s_i<H_i$, $\sum_i c_i s_i\le R/2$. For each marker sheet integrate over $h_i\in I_i$, $\sum_i c_i h_i\le R$. The last three factors are $w(h_i)$. The first is the length of the interval of $d_1$ cut out by that sheet's inequalities. Denote those integrals by $M_l,M_u$. A specified inverse sheet in the first pair has one quarter of the full preimage measure. Hence $\mu(P\cup Q)=a^4-D+(M_l+M_u)/4$.

All slice widths are piecewise affine with rational breakpoints. The verifier computes the integrals in two ways. It convolves the value and slope jumps of the slice functions as truncated powers. It also partitions the domain into boxes of affinity, uses inclusion-exclusion on the upper faces and integrates each monomial over a positive simplex. Both calculations give
$$
 \mu(P\cup Q)=
 \frac{295256342110780541640566673642302511180526845297580613472934050657639789304449988529}
 {38158212167224046777531792074555530000000000000000000000000000000000000000000000000000}.
$$
Run `python3 tools/erdos142/check_wide_product.py` for the individual fractions and the comparisons of fourth powers giving the displayed bounds for $A$. The integrals are deterministic. The Lean replay covers the geometric declarations. The volume calculation and the integer projection are separate from that kernel check. [Rational verifier](../tools/erdos142/check_wide_product.py) · [Lean replay](../tools/erdos142/check_torus_lean.py)
