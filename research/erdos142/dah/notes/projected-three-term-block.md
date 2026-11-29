# A third inverse sheet in the ten-dimensional construction

For the ordinary integer three-term extremal function, the construction below gives
$$
 r_3(N)\gg N(\log N)^{1/4}\exp\!\big[-2\sqrt{\log(1/A)\log N}\big],
 \qquad 0.30230238896352<A<0.30230238896355.
$$
All logarithms are natural. The coefficient is $2.18753511935508\ldots$. The previous ten-dimensional construction gives $2.18881348813378\ldots$. The improvement comes from allowing a third inverse image of the doubling map on a region of positive area. A projection of rational polyhedra gives the region and certifies the mixed midpoint inequalities. The gap to the three-term upper bound remains open. [Previous ten-dimensional construction](nested-three-term-block.md) · [Product-shell transfer](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

## The set

Use five pairs of torus coordinates. Keep $v=5/4$, $l=1/3$, $k=17/50$, $b=3/50$, and $\eta=10^{-8}$. Recall the ordinary set $U_j$ for $j=l,k$. At $0\le t<1/2$ its fiber is the open interval centered at $3/8$ with radius $\min(1/4,1/4+v(t-j)/2)$. At $1/2\le t<1/2+j$ the centers are $1/8,5/8$, and both radii equal $\min(1/8,v(t-j)/2,v(1/2+j-t)/2)$. For a point of $U_l$ put $s=1/2+l-t$.

Set $c=(21/20,1,1,1,1)$ and $R=141/50$. Retain the ordinary part $P=\{x\in U_l^5:c\cdot s(x)>R/2\}$. Write the doubled coordinates of each added point as $(2l-h_i,1/4+d_i)$ modulo one, with $0\le h_i<1$ and $-1/2\le d_i<1/2$. Require $c\cdot h\le R$. For $i=2,3,4,5$ take all four inverse images if $\Xi_i=(h_i-b,d_i+3/8)\bmod1$ belongs to $U_k$. These inner fibers satisfy $2|d_i|<vh_i$. [Verification of the secondary fibers](nested-three-term-block.md#ordinary-points-and-added-points)

For the first pair use $p=h/2+d/v$ and $q=h/2-d/v$. The candidate domain $D$ consists of
$$
 -11/40<d<9/40,\qquad p>0,\quad q>\eta,\quad
 h<1/2+2|d|/v.
$$
On the negative side $d<0$ also require $h<7/8$, and on the positive side require $h<5/6$. Discard the line $d=0$. Its two components are open convex polygons. For $(\tau,\sigma)\in\{0,1\}^2$ the corresponding physical point is
$$
 z_{\tau,\sigma}(h,d)=(l-h/2+\tau/2,\;1/8+d/2+\sigma/2)\pmod1.
$$
Take its sheet in the added part $Q$ precisely when both following requirements hold.

1. The physical point lies outside the three closed ordinary-band polygons (and their period translates).
2. There is no $(h_y,d_y)\in\overline{D}$ with $q_y\ge q_z-\eta$ for which $(2l-h_y,1/4+d_y)-z_{\tau,\sigma}(h_z,d_z)$ belongs to those closed bands modulo one.

This is a bounded, explicit polyhedral description with two auxiliary real variables. The use of closures includes forbidden lines and points in the exclusion. Finite unions of cell boundaries can also be discarded throughout the area calculation.

## Midpoint proof

The first requirement separates $P$ and $Q$. If $x,z\in P$ and their midpoint $y\in Q$, the single-pair ordinary endpoint identity gives $s_i(x)+s_i(z)=h_i(y)$ in every pair because $2|d_i|<vh_i$. This contradicts the two strict ordinary cutoffs. If $y,z\in Q$ and $x=2y-z\in P$, the second requirement on the first sheet of $z$ gives $q_z>q_y+\eta$. The first double of $y$ is independent of its inverse sheet. [Ordinary endpoint identity](nested-three-term-block.md#two-bands-and-a-restriction-on-ordinary-endpoint-sums)

On any all-$Q$ modular midpoint triple, $d_x+d_z-2d_y$ is an integer of absolute value less than one, since the new displacement interval still has length $1/2$. Thus it vanishes. By $h>2|d|/v$, the upper bound on $h_y$, and the triangle inequality,
$$
 h_x+h_z-2h_y>2(|d_x|+|d_z|-2|d_y|)/v-1\ge-1 .
$$
The integer on the left is nonnegative. In particular $q_x+q_z-2q_y\ge0$.

For completeness, on $P$ sum the five ordinary heights $F(t,u)=8t^2+(t-1/2)^2u^2\in[0,9]$ with $u$ the displacement from the relevant center. On $Q$ take
$$
 G=1000\exp(2q_1/\eta)+64h_1+h_1^2+d_1^2+
 \sum_{i=2}^5 F(\Xi_i).
$$
In an all-$Q$ triple the exponential has nonnegative surplus by convexity and monotonicity. A positive integral carry contributes at least 64 from the linear term. With zero carry the two squares provide half the squared ordinary differences of $h$ and $d$. The four secondary pairs always satisfy their ordinary weighted height inequalities. In a mixed triple with midpoint in $Q$, the exponential surplus exceeds $1000(e^2-2)$ by the strict gap in $q$, dominating all other terms. In a mixed triple with midpoint in $P$, an added endpoint contributes at least 1000 and the midpoint costs at most 90. All ordinary triples keep the ordinary inequality. These estimates give the squared doubled endpoint-distance bound with factor 32 and the same weights as in the previous ten-dimensional proof. Their negative logarithms are integrable. The product-shell argument applies with $A=\mu(P\cup Q)^{1/5}$. [Weighted inequality and transfer](nested-three-term-block.md#height-and-volume)

## Exact projection and volume

For each sheet work in $(p_y,q_y,h_z,q_z)$. Put $p_z=h_z-q_z$ and $d=v(h/2-q)$. For each of the two candidate midpoint polygons and each ordinary-band polygon, the forbidden mixed condition is the intersection of their closed halfspaces with $q_z-q_y\le\eta$. Substitute in the ordinary band the expressions
$$
 t=l-h_y+h_z/2-\tau/2+n_t,\qquad
 a=1/8+\sigma/2+d_y-d_z/2+n_a .
$$
These expressions represent $2y-z$ because $+\sigma/2$ and $-\sigma/2$ agree modulo one. The shifts $-1\le n_t\le2$, $-1\le n_a\le1$ cover every translate meeting $[0,1]^2$ by the displayed coordinate ranges. The same shifts suffice in the first physical-point test.

Eliminate $p_y$ and then $q_y$. With the convention that a row is at most zero, a positive leading coefficient $a$ and a negative one $b$ contribute $a$ times the tail of the negative row minus $b$ times the tail of the positive row. This exactly compares a lower bound with an upper bound. Rows with zero leading coefficient pass through unchanged. Intersect the result with the unit square in $(h_z,q_z)$ and remove every resulting closed polygon from the sheet. For an independent check on feasibility, the verifier fixes each of 133 resulting vertex occurrences and intersects the original halfplanes directly in the $(p_y,q_y)$-square. Convexity extends these checks from the vertices to the entire projected polygon.

The doubled areas before the five-pair cutoff, including the Jacobian $v$ from $(h,q)$ to $(h,d)$, are

| First sheet $(\tau,\sigma)$ | Convex cells used for integration | Area |
| --- | ---: | ---: |
| $(0,0)$ | 4 | $35669874423999991/144000000000000000$ |
| $(0,1)$ | 2 | $145687475000001/8000000000000000$ |
| $(1,0)$ | 3 | $84968731000001/4000000000000000$ |
| $(1,1)$ | 0 | $0$ |

Slice the retained polygons at fixed $h$. Between any two successive vertex abscissas of a cell the slice width is affine. Sum these widths and intersect their product with the four inner fiber widths on $c\cdot h\le R$. The first sheet choice divides this integral by four. The ordinary deletion integrates five original widths over $c\cdot s\le R/2$. The result is
$$
 \mu(P\cup Q)=
 \frac{5559163730166181207007075336372923684335950242033268392077634683790702355139328334577725072786649197}
 {2201920166701301760000000000000000000000000000000000000000000000000000000000000000000000000000000000000}.
$$
Both integrals agree exactly when evaluated by truncated-power convolutions and by integer arithmetic on the boxes. A separate integer-grid implementation checks the mixed and all-added implications at denominators 24, 48, 72 and 96. The deterministic reproduction command is `python3 tools/erdos142/check_projected_marker.py`. The real-domain proof uses the exact halfspaces above. [Projection and volume checker](../tools/erdos142/check_projected_marker.py)
