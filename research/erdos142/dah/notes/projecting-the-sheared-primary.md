# A ten-dimensional construction with sheared primary and secondary coordinates

For the ordinary integer three-term problem, with natural logarithms,
$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}],\qquad
 2.15854070398420<C<2.15854070398422.
$$
The previous twelve-dimensional construction gave $C=2.164940842322\ldots$. Using the sheared planar set in every pair increases the ordinary volume. A new calculation of the inverse sheets determines which additional points survive that change. [Sheared planar set and its height](sheared-transverse-fibers.md) · [Projection to the integer interval](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

## The three parts

Use five torus pairs. In each ordinary pair take the preceding planar set $O$, with $v=52/49$, $\delta=7/160$, $\lambda=2\delta$, $H=1/2+1/(2v)$ and time deficit $s=H-h$. Its physical ordinate is $d+\lambda h$ and $2|d|<vh$. Take $c=(87/91,1,1,1,1)$ and $R=143/47$. The ordinary part $P$ has $c\cdot s>R/2$. The two added parts $Q,E$ have $c\cdot h<R$. For their four secondary pairs take every inverse sheet of the doubled points from the preceding construction. The deficit identity holds in each such pair. [Secondary doubles and deficit identity](sheared-transverse-fibers.md#the-twelve-dimensional-transfer)

Write a primary doubled point as $w=(B-h,A+D)$ modulo one, where $B=1/v$ and $A=1/2+\lambda/v$. First define the candidate region for $Q$. Put
$$
 t_0=1/240,\qquad
 \phi(D)=-1/140+\max\{-(13/8)(D-t_0),\ (33/14)(D-t_0)\},\qquad
 L(w)=h/2-(35/31)D .
$$
Impose $0<h<1$, $|D+1/16|<1/4$, $2|D+\lambda h|<vh$ and $\phi(D)<h<\phi(D)+1/2$. For $D<t_0$ impose $h<16/17$ as well. Call the two open resulting polygons $U$ after discarding their common dividing line. For $w_z\in U$ and $i\in\{0,1\}^2$, use the primary physical point $z=(w_z+i)/2$ in $Q$ if there is no $w_y\in\overline U$ with
$$
 w_y-z\in \overline O\pmod1,\qquad L(w_z)\le L(w_y)+10^{-8}.       \tag{1}
$$
Using the seven closed ordinary polygons in the verifier as $\overline O$ includes all cut lines of the time subdivision.

For the primary double of $E$, start in $0<h<1$ with $|D+\lambda h|<1/2$ and $2|D+\lambda h|<vh$. In that window discard all period translates of sums of a closed ordinary and a closed physical $Q$ polygon, and of any two closed physical $Q$ polygons. Call the remaining open region $G$. Its two representative coordinate ranges have lengths below $1/2$. Put $L_E(w)=-w_2$. Retain the primary physical point $(w_z+i)/2$ of $E$ when $w_z\in G$ and (1) has no witness with $w_y\in\overline G$, $L_E$ replacing $L$, and the closed ordinary and $Q$ polygons together as the support. In these definitions the first double is independent of its inverse sheet. All polyhedral boundaries may be discarded for volume.

## Why the height works

For a primary sum of two ordinary points to either kind of added double, $s_x+s_z\equiv h\pmod1$. If this sum were $1+h$, then $h_x+h_z=B-h$. The physical ordinate equality gives $d_x+d_z-(D+\lambda h)\equiv1/2\pmod1$. The three cone bounds give an absolute value strictly below $v(h_x+h_z+h)/2=1/2$. Thus $s_x+s_z=h$. With the four secondary identities, the two ordinary cutoffs exclude $P+P$ into any added double. The definition of $G$ excludes $P+Q,Q+Q$ into a double of $E$.

On a triple of points from $Q$ the primary $D$'s lift to an ordinary real midpoint since their representative range has length $1/2$ and the endpoints of that range are excluded. By convexity of $\phi$,
$$
 h_x+h_z-2h_y>\phi(D_x)+\phi(D_z)-2\phi(D_y)-1\ge-1 .
$$
The integer on the left is therefore nonnegative. This also proves nonnegative surplus for $L$. In an all-$E$ triple both first double coordinates lift to an ordinary midpoint by the ranges of $G$, so the affine function $L_E$ has zero surplus. In a mixed triple with midpoint and one endpoint of the newest type, the relevant test (1) gives a strict increase of more than $10^{-8}$ at the new endpoint. The parts are disjoint by the ordinary endpoint exclusion and the gap, or by testing a coincident pair in (1).

On $P$ sum the five ordinary planar heights. On $Q$ use a large multiple of $\exp(2(L-\inf_U L)/10^{-8})$ together with $64h+h^2+D^2$ and the four secondary heights. On $E$ use a still larger multiple of $\exp(2(L_E-\inf_G L_E)/10^{-8})$, the squared norm of the first real double and the four secondary heights. In all-new triples, convexity of the exponential gives nonnegative surplus. At zero primary carry the squares give half the squared differences. A positive primary carry on $Q$ contributes at least 64 from its linear time. For mixed triples the strict increase multiplies the new exponential at the endpoint by more than $e^2$ relative to the midpoint, or an endpoint of a newer type dominates a midpoint of an older type. All nonexponential terms are bounded. This gives the weighted shell inequality for the common physical endpoint multiple four, with integrable negative log weights as before. [Detailed mixed-height and transfer arguments](character-fibers.md#five-secondary-pairs-with-a-common-cutoff)

## Exact checks

For each inverse sheet, (1) cuts the product of a midpoint polygon and a possible old endpoint polygon by one affine inequality. Projecting the surviving vertices and edge intersections gives the forbidden polygon. The checker independently eliminates both midpoint coordinates by Fourier–Motzkin elimination. It checks areas and vertex containment on 126 domain comparisons for $Q$ and 140 for $E$. For the gap it subtracts 393 translated sum supports, then checks a separating line for every retained cell against each pair of original summands.

The doubled primary areas for $Q$ on sheets $(0,0),(0,1),(1,0),(1,1)$ are $0.01489129732530\ldots$, $0.24509175609546\ldots$, zero and $0.05823462882661\ldots$. The third part adds three sheets of area $0.00360919754061\ldots$ each. For integration, slice these polygons at fixed $h$ and apply the five-pair cutoff. The ordinary contribution uses the reflected planar widths on $c\cdot s>R/2$. The two added contributions divide the primary sheet integrals by four. Rational box integration and truncated-power convolution give the same volume $S$. The coefficient above is $2\sqrt{-\log(S^{1/5})}$.

Run `python3 tools/erdos142/check_sheared_primary.py` to reproduce the two polygon projections, separation checks and exact volume. The Lean declarations verify convexity of the primary height boundary, positivity of the integral time carry and the ordering surplus. [Exact verifier](../tools/erdos142/check_sheared_primary.py) · [Lean declarations](../tools/erdos142/ProjectedShear.lean)
