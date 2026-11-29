# A six-dimensional lower bound for three-term progressions

For the integer interval, with natural logarithms, this construction proves
$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-2\sqrt{\log(1/A)\log N}],
 \qquad 0.29759645346<A<0.29759645347 .
$$
The exponent coefficient is $2.201832775868\ldots$. The preceding eight-dimensional block gives $2.204915494566\ldots$, and Elsholtz, Hunter, Proske and Sauermann give $2.220039\ldots$ in the same logarithmic units. The gain comes from allowing some time coordinates to wrap in one direction. The matching upper asymptotic remains open. [Previous eight-dimensional result](torus-wide-product.md) · [Elsholtz, Hunter, Proske and Sauermann, Theorem 1.1](https://arxiv.org/html/2406.12290v1)

## The set in the torus

Take three copies of the ordinary two-dimensional block $U$ with slope $v=191/153$. Its first coordinate is time $t$, and its transverse coordinate is its arc center plus a displacement $u$. At a low time $0\le t<1/2$ the center is $3/8$ and the transverse interval has width $\min(1/2,1/2+v(t-1/3))$. At high times $1/2\le t<5/6$ the two centers are $1/8,5/8$, each with displacement bounded by
$$
 |u|<\min(1/8,\ v(t-1/3)/2,\ v(5/6-t)/2).
$$
Write $s=5/6-t$ for the ordinary time deficit. The area of $U$ is $a=1/2-v/12-1/(8v)$. Its bounded height already controls midpoint distances with an integrable transverse weight. [Ordinary height and area](torus-lower-bound.md#a-bounded-height-on-the-untrimmed-block)

Use $c=(58/59,1,1)$, $R=213/170$, $H=2/3$, $\eta=10^{-8}$, and $\gamma=1/(2v)$. From $U^3$ delete points satisfying **all** of the following conditions.

- Each $s_i<H$, and $c\cdot s\le R/2$.
- At each low coordinate, $|u_i|>1/4-v(1-s_i)/2$.

Call the rest $P$. To define the additional set $Q$, write the double of its $i$th pair in ordinary circle coordinates as $(2/3-h_i,1/4+d_i)$. Require
$$
 0<h_i<H,\qquad 2|d_i|<\min(1/2,vh_i,v(1-h_i)),\qquad
 h_i<1/2+2|d_i|/v,\qquad c\cdot h\le R.                             \tag{1}
$$
Thus, at a fixed displacement, the time interval begins at $2|d_i|/v$ and has length at most $1/2$. Put
$$
 p_i=h_i/2+d_i/v,\qquad q_i=h_i/2-d_i/v .
$$
They are positive and $q_i<p_i+\gamma$. Require $q_1\ge\eta$. In the first pair take time $1/3-h_1/2$ and ordinate $1/8+d_1/2$. Also allow the ordinate $5/8+d_1/2$ when $q_1\ge\gamma+p_1/2+\eta$. Take all four inverse sheets for each of the last two pairs. At the first time the low ordinary interval has edges $1/8+vh_1/4$ and $5/8-vh_1/4$. The strict bound $|d_1|<vh_1/2$ puts each selected ordinate outside that interval, so $Q$ is disjoint from $U^3$.

## Midpoints of two ordinary endpoints

For any $h,d$ in (1), $(5/6-h/2,1/8+d/2)$ is an ordinary high point and its double is $(2/3-h,1/4+d)$. If two ordinary endpoints sum to this double, their deficits satisfy $s_x+s_z=h$. This follows from the no-upward-wrap property of $U$ applied to the displayed high midpoint and the time range $[0,5/6)$. [High-lift and deficit lemmas](torus-wide-product.md#which-progressions-can-cross-between-the-two-parts)

If $x$ is low then $s_x>1/3$ and the other endpoint is high because $h<2/3$. Their ordinate centers sum to $1/2$ or $1$. The congruence for their transverse displacements gives $d-u_x-u_z=\pm1/4$, since its magnitude is less than $5/8$. In particular
$$
 1/4\le |u_x|+|u_z|+|d|
 < |u_x|+v s_z/2+v(1-h)/2
 = |u_x|+v(1-s_x)/2.
$$
The same applies to every low endpoint. For any proposed $Q$ midpoint of two $P$ endpoints, both endpoints would therefore satisfy the low-coordinate restrictions in the deletion and $s_i<H$ in every coordinate. Their weighted sums add to at most $R$, so at least one endpoint was deleted. This rules out the triple.

## A midpoint and one endpoint in the additional set

Let $y,z\in Q$, let $x=2y-z$ be ordinary, and use just their first pair for this comparison. Suppress the subscript 1. The time of $x$ is congruent to
$$
 T=1/3-h_y+h_z/2\in(-1/3,2/3).
$$
Its ordinate is congruent to $b+d_y-d_z/2$, where $b=1/8$ for a lower-sheet $z$ and $b=5/8$ for an upper-sheet $z$. Put $e=d_y-d_z/2$, so $|e|<3/8$.

If $T<0$, the time of $x$ would be $1+T>2/3$ and $x$ would be high. Its transverse displacement must equal $e$. Indeed the possible center difference is a multiple of $1/2$, and the actual displacement has magnitude less than $1/8$. The falling edge of the high arc gives
$$
 2|e|/v < h_y-h_z/2-1/2 .
$$
Together with $2|d_z|/v<h_z$ and the triangle inequality this implies $2|d_y|/v<h_y-1/2$, contradicting (1). Hence $x$ has actual time $T$.

If $x$ is high, its rising edge gives $2|e|/v<h_z/2-h_y$, so **both** $p_z>2p_y$ and $q_z>2q_y$. If $x$ is low, the representative is $b+e$. In the lower-sheet case a negative representative would wrap above $3/4$, outside $U$. In the upper-sheet case the representative belongs to $(1/4,1)$. The lower or upper affine low edge gives respectively
$$
 e>v(h_y-h_z/2)/2,\qquad e<-v(h_y-h_z/2)/2.
$$
Thus a lower-sheet $z$ always gives $q_z>2q_y$. An upper-sheet $z$ always gives $p_z>2p_y$. Since $q_y<p_y+\gamma$ and the extra sheet requires $q_z\ge\gamma+p_z/2+\eta$, the conclusion in either case is $q_z>q_y+\eta$. The argument allows all first-coordinate times in (1).

## The height on six coordinates

If $x,y,z\in Q$ form a midpoint progression, the $d$-coordinates lift ordinarily because their range is the open interval $(-1/4,1/4)$. The integer time carry $h_x+h_z-2h_y$ is nonnegative in every pair. Indeed it is strictly greater than
$$
 \frac2v(|d_x|+|d_z|-2|d_y|)-1\ge-1 .
$$
This also gives $q_x+q_z\ge2q_y$ in the first pair. On $Q$ take the bounded height
$$
 G=1000\exp(2q_1/\eta)+64\sum_i h_i+
   \sum_i\big[(2/3-h_i)^2+(1/4+d_i)^2\big].
$$
On $P$ keep the sum of the three ordinary heights, which lies between 0 and 27. All weights on $Q$ are one, and $P$ uses the ordinary distance weights.

For a triple in $Q$ the exponential adds nonnegative surplus by convexity and monotonicity. If any carry is positive the linear term contributes at least 64, while the square terms can cost at most 12. If all carries vanish the doubled coordinates form an ordinary midpoint in every coordinate and the square surplus equals half the sum of their squared ordinary endpoint differences. For a midpoint in $Q$ with just one endpoint there, the exponential surplus is at least $1000(\exp(2)-2)$ by the first-coordinate growth. The other midpoint contributions cost at most $2(128+6)$. For an ordinary midpoint with a $Q$ endpoint the latter has height at least 1000 and the midpoint costs at most 54. The all-ordinary case follows from its original height inequality. In all cases,
$$
 \sum_{i=1}^{6} w_i(x)^2\|2(z_i-x_i)\|^2
 \ \le\ 32\,[G(x)+G(z)-2G(y)] .
$$
The weights are positive almost everywhere and their negative logarithms are integrable. The product-shell projection now gives the stated integer bound with $A=\mu(P\cup Q)^{1/3}$. [Weighted projection and dimension choice](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

## Volume and verification

The ordinary width as a function of $s$ is $n(s)$ from the preceding block. At $s>1-1/(2v)$ subtract $1/2-v(1-s)$ from this width when integrating the deletion, by the low-endpoint condition. For a sheet of $Q$ integrate the interval of allowed $d$ at each $h$. At $h>1/2$ it consists of the portions above $v(h-1/2)/2$ and below its negative. The remaining constraints are affine on each portion. The deletion cutoff is $c\cdot s\le R/2$ and each marker cutoff is $c\cdot h\le R$. Each first-coordinate inverse sheet contributes one quarter of its doubled measure.

Two exact integrations, using convolution of piecewise affine widths and separate inclusion-exclusion over boxes, give
$$
 \mu(P\cup Q)=
 \frac{636907710973643363748308729835009167628181313165374057837183508661633699581}
      {24165359088010801363965787592194981800000000000000000000000000000000000000000}.
$$
The simpler choice $v=5/4,\ c=(1,1,1),\ R=5/4$ gives exponent coefficient $2.20184102$. The displayed rational parameters were selected by numerical search; their proof uses the exact integrations. No optimality is asserted. [Rational volume and finite geometry checker](../tools/erdos142/check_curved_marker.py) · [Integration routines](../tools/erdos142/check_wide_product.py)

Run the first command below from the research checkout and the second in the pinned formal-conjectures checkout. In addition to the volumes, the Python checker enumerates all pairs of grid points defining the mixed configurations and the possible time carries at mesh denominators 24, 48, 72 and 96. It separately tests ordinary endpoint pairs against the low-endpoint restriction. Lean 4.33.1 checks the signed carry, negative-wrap exclusion, high-edge growth, high-sheet identification, extra-sheet growth and low-endpoint inequality. The axiom report lists propositional extensionality, classical choice and quotient soundness. The six-dimensional construction and its full integer projection are written arguments. [Lean declarations](../tools/erdos142/CurvedMarker.lean)

~~~sh
python3 tools/erdos142/check_curved_marker.py
lake env lean -DwarningAsError=true /path/to/CurvedMarker.lean
~~~
