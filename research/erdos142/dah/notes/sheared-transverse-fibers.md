# Shearing the transverse fibers

For three-term progressions in the integer interval we obtain
$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}],\qquad
 2.16494084232142<C<2.16494084232145.
$$
The previous twelve-dimensional construction gave $2.170110106320\ldots$. A linear shear moves the interval of forbidden doubled ordinates. This permits longer positive transverse intervals at the times where the previous fibers were narrowest. The two-dimensional family alone has areas approaching $(17-6\sqrt2)/28$. [Preceding construction](one-sided-transverse-carries.md) · [Projection to the interval](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

## The planar set

Write $W=v/4$, $H=1/2+1/(2v)$ and $a=v(h-1/2)/2$ for $0<h<H$. Take $1\le v<5/4$ and write $\delta=W-1/4+\eta$ with $0<\eta<5/4-v$. Put
$$
 a_r=(1-3W-\delta)/2,\qquad a_t=a_r/3,\qquad
 a_l=(W-\delta)/2,\qquad a_n=(1/2-W+\delta)/2.
$$
Then $0<a_t<a_r\le a_l<a_n<1/4$. Use a small positive $\epsilon$ and take physical torus coordinates
$$
             (h,b)=(h,d+2\delta h)\pmod1,\qquad e=d+\delta.
$$
In each formula $d$ is the indicated real representative. Impose throughout
$$
                 2|d|<vh,\qquad \|2e\|>v(h-1/2).                  \tag{1}
$$
The subset comprises three time ranges.

1. For $a<a_t$ use $|d|<1/4$ and set $q=d$.
2. For $a_t<a<a_n$ use the two intervals
   $$
   a+\epsilon< e < z_p(a)=\min\big(W+a+\delta,\ 1/2-a,\ (1-W+\delta)/2\big)
   $$
   and
   $$
   u_n(a)+\epsilon<-e<z_n(a)=W+a-\delta,\qquad u_n(a)=\max(a,a_l).
   $$
   Partition $(a_t,a_n)$ into equal open intervals of length at most $\epsilon$. For positive $e$ set $q=e$ and for negative $e$ set $q=1/2+e$.
3. For $a_n<a<1/4$ take $a<|e|<1/2-a$ and use the same $q$ as in the middle range.

Omit the finitely many time boundaries. Both upper limits in the middle range lie inside the cone in (1) and below $1/2-a$. In the last range $1/2-a\le W+a-\delta\le W+a+\delta$, so (1) holds on the displayed intervals there as well. The shear has Jacobian one in each physical chart.

## Midpoints and area

An upward time carry has $h_x+h_z=2h_y-1$. The physical ordinate congruence then gives $d_x+d_z\equiv2d_y+2\delta=2e_y\pmod1$. This contradicts (1) at $y$ because $|d_x|+|d_z|<v(h_x+h_z)/2$.

At zero time carry the $d$ and $e$ coordinates satisfy the ordinary modular midpoint congruence. For endpoints in the low interval the $q$'s have ordinary real midpoint. For endpoints in the final interval, $1/8<q<3/8$ since $a_n>1/8$; the half-integral $q$-defect again vanishes. On a single middle time interval the same-sign case has integral defect, which vanishes because $0<q<1/2$. For opposite signs let $p,z$ denote the positive and negative endpoint magnitudes of $e$. At the midpoint parameter $a_y$ the pointwise bounds satisfy
$$
 2z_p(a_y)+z_n(a_y)\le1+a_y,\qquad z_n(a_y)\le a_y+2u_n(a_y).
$$
The first follows by using the constant term in $z_p$, and the second by using $u_n\ge a_l$. Since $a$ is affine in $h$, the sum of the distances from $a_y$ to the two endpoint parameters is at most $\epsilon$. The positive lower bound has an inward margin $\epsilon$ and $z_n$ has slope one. Hence
$$
 p+1/2-z>a_y+1/2-z_n(a_y)\ge2q_y-1/2
$$
whether the midpoint has positive or negative $e$. This excludes the negative half-unit carry and proves $q_x+q_z\ge2q_y$.

On each time interval $(L,R)$ the previous height $8h^2+w(h)^2q^2$, with $w=(h-L)(R-h)$, applies. In a single band with zero time carry, $\|2(d_x-d_z)\|\le2|q_x-q_z|$. Passing to the physical ordinate adds at most $4\delta |h_x-h_z|$ to the doubled endpoint distance. Since $w\le1/4$ and $\delta<1/4$, a factor of two covers the change in the squared weighted inequality. Across two bands or at positive time carry the preceding uniform estimates apply directly to the bounded physical distance. Thus a constant of 128 suffices, and the negative log weights are integrable. [Hessian and interval-boundary estimates](one-sided-transverse-carries.md#a-bounded-height-across-all-intervals)

In the low range the width starts at $vh$, reaches $1/2$ and then decreases as $1/2-2a$ after $h=1/2$. In this last part the half-unit interval in $d$ contains a full period of the excluded doubled-ordinate condition, giving a loss of exactly $2a$ for any displacement $\delta$. In the middle range the widths before subtracting $2\epsilon$ are
$$
 (3W+\delta)/2+a \quad(a_t<a<a_r),\qquad
 1/2 \quad(a_r<a<a_l),\qquad
 1/2+W-\delta-2a\quad(a_l<a<a_n).
$$
The final width is $1-4a$. Integration gives the limiting area
$$
 A_0(v,\delta)=\frac14+\frac1{16v}-
 \frac{(1-3W-\delta)^2}{6v}-\frac{(\delta+1/4-W)^2}{v}.
$$
The finite construction loses exactly $4\epsilon(a_n-a_t)/v$ for sufficiently small $\epsilon$. Completing the square gives the best displacement $\eta=(5/4-v)/7$ and area $17/28-v/7-9/(56v)$. This reaches $(17-6\sqrt2)/28$ at $v=3/(2\sqrt2)$.

## The twelve-dimensional transfer

Use the preceding three primary sets in the first pair. In each of the remaining five pairs take the displayed physical $(h,b)$ for the ordinary part, with deficit $s=H-h$. For each added part use all inverse sheets with physical double
$$
             (2H-h,\ 1/2+2\delta(2H-1)-b)\pmod1 .
$$
Thus the added doubles form a translate of the negative of the planar set. They inherit its modular midpoint and weighted distance estimates. If two ordinary endpoints give such a double, their deficit sum is congruent to $h$. An extra unit would imply $h_x+h_z=2H-1-h$. Substituting this equality into the physical ordinate congruence cancels the shear and gives
$$
        d_x+d_z+d\equiv1/2\pmod1,\qquad
        |d_x+d_z+d|<v(h_x+h_z+h)/2=1/2.
$$
The contradiction proves the required exact deficit identity. The primary exclusions and the mixed height increases apply as before. [Proof for all three primary types](character-fibers.md#five-secondary-pairs-with-a-common-cutoff)

Take $v=52/49$, $\delta=7/160$, $\epsilon=10^{-8}$, all six cutoff weights equal to one, and $R=439/120$. The usual six-pair integral has sixth root between $0.30982668679826$ and $0.30982668679828$. The product-shell theorem gives the coefficient displayed above. In particular this is a lower bound for the original function $r_3(N)$.

Run `python3 tools/erdos142/check_sheared_fibers.py` for exact integration using both truncated powers and box faces. An independent grid calculation works directly in the physical coordinates $(h,b)$, with no assumption of a modular midpoint in the sheared representatives. On the 120-grid it checks 5,434,098 midpoint triples and 9,451,242 qualifying endpoint sums. The Lean verification covers the two shear identities, the local ordinate inequality and the square completion for the area. [Exact checks](../tools/erdos142/check_sheared_fibers.py) · [Lean lemmas](../tools/erdos142/ShearedFibers.lean)
