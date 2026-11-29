# Adding a third part to the ten-dimensional midpoint construction

For the ordinary interval extremum,

$$
  r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}],
  \qquad 2.18644772407092<C<2.18644772407095 .
$$

The preceding sumset projection gave $2.187522950233$. The third part uses three inverse sheets over most of the two-dimensional region previously identified as missing from the sumset. Its first-pair height uses the maximum of two affine functions. [Preceding bound and the five polygons in the gap](compressed-torus-block.md) · [Original ten-dimensional construction](projected-three-term-block.md)

## The added points

Use the notation of the preceding construction, with $B=P\cup Q$ in five torus coordinate pairs. In each pair write a sum as $w=(2l-h,1/4+d)$ modulo one, with $l=1/3$. Let $G$ be the open first-pair gap previously certified. Use the actual real representatives $(r,a)$ of its five polygons. Their joint coordinate ranges both have length strictly below $1/2$. Let $O$ consist of the three closed ordinary first-pair polygons and the nine closed physical polygons covering the first pair of $Q$, including their period translates. Set

$$
 \psi(r,a)=\max\{-a,-r-17/100\},\qquad \eta=10^{-8}.
$$

For $w_z\in G$ and a sheet $e\in\{0,1\}^2$, retain the physical first pair $z_1=(w_z+e)/2$ modulo one if there is **no** $w_y\in\overline G$ with

$$
          w_y-z_1\in O,\qquad \psi(w_z)-\psi(w_y)\le\eta .            \tag{1}
$$

In pairs $i=2,3,4,5$, use all inverse sheets with doubles $w_i=(2l-h_i,1/4+d_i)$ satisfying $\Xi_i=(h_i-3/50,d_i+3/8)\bmod1\in U_{17/50}$. Impose the single cutoff $(21/20)h_1+h_2+h_3+h_4+h_5<141/50$, exactly as for the old marker. These points constitute the new part $E$. Each secondary pair satisfies $2|d_i|<(5/4)h_i$. The first-pair gap supplies this inequality in its own pair as well. [Secondary set and the ordinary endpoint identity](nested-three-term-block.md#ordinary-points-and-added-points)

## Midpoint triples

For $y\in E$, its double is in the missing region of $B+B$. In particular $E$ is disjoint from $B$, and two old endpoints cannot have a midpoint in $E$. If $y,z\in E$ and $x=2y-z\in B$, the first physical pair of $x$ lies in $O$. By (1) the endpoint has $\psi(w_z)>\psi(w_y)+\eta$.

On $B$ keep the old bounded nonnegative height. On $E$ use

$$
     K\exp\big(2(\psi(w_1)-\inf_G\psi)/\eta\big)
         +\|w_1\|^2+\sum_{i=2}^5 F(\Xi_i)
$$

with $K$ larger than 200 times one plus the maximum of the old and nonexponential height bounds. In an all-new triple the doubled first coordinates of the three points lift to an ordinary midpoint in both components, since the representative ranges each have length below $1/2$. The exponential has nonnegative surplus by convexity, and the squared norm controls the squared difference of the doubled first endpoints. The four secondary terms give their usual weighted squared-difference inequalities. In a mixed triple with midpoint in $E$ the exponential at the new endpoint exceeds $e^2$ times that at the midpoint. With an old midpoint a new endpoint contributes at least $K$. These estimates cover the bounded height terms and the squared torus distances in each mixed case.

The resulting height controls the squared doubled endpoint distances with positive weights almost everywhere and integrable negative log weights, just as in the old block. On the new secondary pairs integrability follows from the full inner set by restricting its measure and applying the measure-preserving doubled affine map. The ordinary product-shell projection applies. [Projection proof](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

## Volume and independent checks

The surviving doubled first-pair areas by sheet are

| Sheet | Positive-area cells | Doubled area |
| --- | ---: | ---: |
| $(0,0)$ | 8 | $38046848682505193/7200000000000000000$ |
| $(0,1)$ | 9 | $2259974798793043177/460800000000000000000$ |
| $(1,0)$ | 8 | $38046848682505193/7200000000000000000$ |
| $(1,1)$ | 0 | $0$ |

For each affine region of $\psi$ in the midpoint and endpoint, express the forbidden endpoint as $w_z=2(w_y-x+j)-e$ for an old first pair $x$ and an integer period shift $j$. Before the last inequality in (1) the source variables range over a product of two polygons. Intersecting this product with one halfspace gives vertices from retained product vertices and from plane crossings of product edges. Map them to $w_z$ and take the convex hull. The independent calculation eliminates the original two midpoint coordinates by Fourier–Motzkin elimination. The projected regions agree on every one of 195 domain comparisons in positive area, with containment checked at every vertex. The definition (1) also removes every forbidden boundary point.

Integrating the surviving first-pair widths against the four inner widths under the cutoff, and dividing by four for the first inverse sheets, adds $0.00001505476833662\ldots$ to the torus volume. Truncated powers and independent integration on boxes agree exactly. The fifth root of the total volume is $0.3026620590633693\ldots$. The coefficient in the displayed lower bound is twice the square root of the negative logarithm of this fifth root.

Run `python3 tools/erdos142/check_extra_gap_layer.py` to print the exact added volume and replay both checks using rational arithmetic. [Verifier](../tools/erdos142/check_extra_gap_layer.py)
