# A one-sided carry in the transverse coordinate

For the ordinary three-term extremum the construction below gives
$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}],
 \qquad 2.17011010631960<C<2.17011010631962 .
$$
The previous twelve-dimensional construction gave $C=2.181018871416\ldots$. The new fibers allow the lifted transverse midpoint to fall below the ordinary average of the lifted endpoints. The square of this nonnegative coordinate then gives the required height inequality. The two-dimensional construction alone has area arbitrarily close to $29/96$. [Preceding construction and product transfer](character-fibers.md)

## The planar set

Represent torus coordinates by $0<h<1$ and $-1/2<d<1/2$. Fix any positive integer $J$, put $T=7/12$, $P=3/4$ and $e=1/(24J)$. Throughout require the two inequalities
$$
             2|d|<h,\qquad \|2d\|>h-1/2 .                         \tag{1}
$$
Use these additional conditions on the three time intervals.

- For $0<h<T$, take $|d|<1/4$ and put $q=d$.
- For $T<h<P$, retain positive ordinates and negative ordinates of magnitude greater than $1/8+e$. Put $q=d$ for $d>0$ and $q=1/2+d$ for $d<0$. Subdivide this time interval into $J$ equal open intervals of length $4e$.
- For $P<h<1$, take $1/8<|d|<3/8$ and use the same $q$ as in the middle interval.

Omit the time boundaries. The fiber widths on $(0,1/2)$, $(1/2,T)$, $(T,P)$ and $(P,1)$ are, respectively, $h$, $1-h$, $h/2+1/8-e$ and $2-2h$. In the middle interval the positive magnitudes range from $(h-1/2)/2$ to $h/2$, and the negative magnitudes range from $1/8+e$ to $h/2$. The total area is $29/96-e/6$.

Every modular midpoint triple obeys $h_x+h_z\ge2h_y$ by (1) and the triangle inequality. Suppose first that time lifts ordinarily and the endpoints belong to one of the $J+2$ open intervals. The midpoint is in that interval as well. On the first interval $q_x+q_z=2q_y$ since the three $q$'s lie in $(-1/4,1/4)$ and their defect is an integer. On the final interval they lie in $(1/8,3/8)$ and their defect is a half-integer, again forcing equality.

In a middle interval all $q$'s lie in $(0,1/2)$. With endpoints of the same sign their shifts by $1/2$ have integral sum, so the defect is an integer and vanishes. With opposite signs the only possible negative defect is $-1/2$. Write $h_p,h_n$ for the positive and negative endpoint times and $p,z$ for their positive magnitudes. Their lifted ordinate sum is $p+1/2-z$. If the midpoint is positive, its lifted value is $q_y<h_y/2$. Consequently
$$
 2q_y-1/2<h_y-1/2\le1/4+(h_p-h_n)/2<p+1/2-z .
$$
Here the second inequality uses $h_n\le3/4$ and $2h_y=h_p+h_n$. If the midpoint is negative, its lifted value is $q_y<3/8-e$, so
$$
 2q_y-1/2<1/4-2e\le1/4+(h_p-h_n)/2<p+1/2-z ,
$$
since $h_n-h_p\le4e$. Thus on every middle interval $q_x+q_z\ge2q_y$. Strictly positive transverse carries occur on finite grids inside the construction.

## A bounded height across all intervals

On an interval $(L,R)$ put $w(h)=(h-L)(R-h)$ and
$$
 F(h,d)=8h^2+w(h)^2 q^2 .
$$
Every modular midpoint triple satisfies
$$
 (h_x-h_z)^2+w(h_x)^2\|2(d_x-d_z)\|^2
             \le64\,[F(x)+F(z)-2F(y)].                           \tag{2}
$$

For an ordinary time midpoint in one interval, replace $q_y$ by $(q_x+q_z)/2$ in the height at $y$. This replacement preserves or increases that height because either the ordinates lift ordinarily or $0\le q_y\le(q_x+q_z)/2$. Treat the height as the polynomial $8h^2+w^2q^2$ on this interval. Its Hessian applied to a vector $(a,b)$ equals
$$
 (wb+4w'qa)^2+w^2b^2+[16-(4w+14(w')^2)q^2]a^2\ge a^2+w^2b^2
$$
using $0\le w\le1/4$, $|w'|\le1$, $|q|\le1/2$. Along the straight segment from $x$ to $z$ in the lifted coordinates, concavity gives $w(h(s))\ge(1-s)w(h_x)$. Integrate the second derivative against $\min(s,1-s)$ over $0\le s\le1$ to get the endpoint-minus-twice-midpoint surplus. The kernel integrates to $1/4$ and its product with $(1-s)^2$ integrates to $7/96$. Since $\|2(d_x-d_z)\|\le2|q_x-q_z|$, these bounds give (2).

For ordinary time with endpoints in different intervals put $D=|h_x-h_z|$. The interval boundaries give $w(h_x),w(h_y)\le D$. Thus the surplus is at least $4D^2-D^2/2$ while the left side is at most $5D^2/4$. For a positive time carry the surplus of the time squares alone is at least $1/2$, before multiplying by eight. All transverse terms have magnitude at most $1/64$ and the left side is at most two. Finally $-\log w$ is integrable on each of finitely many intervals. This establishes all hypotheses of the weighted projection.

## The integer bound

Take six pairs with the same three primary sets and the same definitions of the physical secondary pairs as in the preceding construction, substituting the planar set above with $H=1$. The cone $2|d|<h$ still excludes an extra unit in the sum of ordinary deficits. Their doubles satisfy the common primary exclusions. For completeness, in a secondary pair an extra unit would give $h_x+h_z+h=1$ and $d_x+d_z-d\equiv1/2\pmod1$. The first equality and (1) force $|d_x+d_z-d|<1/2$. Equation (2) controls the doubled transverse differences on each planar set. The same mixed heights and the same common physical multiple four therefore apply in all twelve coordinates. [Proof of the cutoffs and mixed midpoint inequalities](character-fibers.md#five-secondary-pairs-with-a-common-cutoff)

Use $J=2500003$, $c=(85/82,1,1,1,1,1)$ and $R=181/48$. The ordinary product has volume $(1/2-(5/4)/12-1/(8(5/4)))(29/96-e/6)^5$. Subtract its lower deficit halfspace and add the two selected primary sheet regions under their common doubled-time cutoff. The exact formula is the preceding twelve-dimensional integral with the four new affine widths. Its sixth root satisfies $0.30809581140647<A<0.30809581140648$ and gives the coefficient $C=2\sqrt{-\log A}$.

The verifier evaluates all three rational integrals independently using box faces and truncated powers. Its separate modular-grid calculation tests (2) and the sign of the transverse carry. With the stated $J$ it checks 4,658,763 midpoint triples on the 120-grid, including 208 positive transverse carries in ordinary time on a single interval. The same checks run with one and three middle intervals to exercise distinct endpoint times in those intervals. The Lean file checks the two carry inequalities and the Hessian estimate. Run `python3 tools/erdos142/check_oriented_fibers.py` to reproduce the volumes and grid counts. [Exact checker](../tools/erdos142/check_oriented_fibers.py) · [Lean declarations](../tools/erdos142/OrientedFibers.lean)
