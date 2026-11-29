# A twelve-dimensional lower bound for three-term progressions

For the integer interval and natural logarithms we obtain

$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}],
 \qquad 2.18101887141535<C<2.18101887141537 .
$$

The preceding ten-dimensional bound had coefficient $2.186447724071$. A transverse coordinate and its double supply different real lifts on two time bands. This gives a two-dimensional block of maximum area $(7-\sqrt5)/16$ within the family below. Five copies supply the secondary coordinates of the twelve-dimensional block. The asymptotic equivalent and even the exponent of $\log N$ in the density loss remain open. [Preceding construction](filling-a-sumset-gap.md) · [Transfer from torus to interval](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

## A block from two circle characters

Write $\|t\|$ for the distance to the nearest integer. Choose $1\le v\le3/2$, set $H=1/2+1/(2v)$ and $T=1/4+3/(8v)$. Represent a torus pair by $0<h<H$ and $-1/2<d<1/2$. In both bands require

$$
                 2|d|<vh,\qquad \|2d\|>v(h-1/2).                    \tag{1}
$$

For $h<T$ also impose $|d|<1/4$. For $h>T$ impose $\|2d-1/2\|<1/4$. The slice at $h=T$ can be discarded. Write $W_v$ for the resulting set. Given any modular midpoint $x+z=2y$ in $W_v$, its time representatives obey $h_x+h_z\ge2h_y$. Indeed the only possible negative carry is $h_x+h_z=2h_y-1$. That equality and (1) would give
$$
 \|2d_y\|\le |d_x|+|d_z|<v(h_x+h_z)/2=v(h_y-1/2).
$$

Let $u$ be the representative in $(-1/4,1/4)$ of $d$ on the lower band and of $2d-1/2$ on the upper band. The bounded height
$$
 F(h,d)=8h^2+(h-T)^2u^2
$$
has the weighted midpoint inequality
$$
 (h_x-h_z)^2+(h_x-T)^2\|2(d_x-d_z)\|^2
       \le32\,[F(x)+F(z)-2F(y)].                                    \tag{2}
$$
For zero time carry with endpoints on one band the midpoint is there too. The three $u$'s have integral midpoint defect strictly between $-1$ and $1$, hence $u_x+u_z=2u_y$. On either band $\|2(d_x-d_z)\|\le2|u_x-u_z|$. Write the times as $T+m-h,T+m,T+m+h$ and the lifted ordinates as $n-b,n,n+b$. The height surplus equals
$$
 (mb+4nh)^2+m^2b^2+(16-14n^2)h^2+2h^2b^2.
$$
Using $|n|<1/4$ and $(m-h)^2\le2m^2+2h^2$ gives (2). For an unwrapped triple across the switch, put $D=|h_x-h_z|$. Then $|h_x-T|\le D$, $|h_y-T|\le D/2$, so the height surplus is at least $4D^2-D^2/32$ and the left side is at most $5D^2/4$. A positive carry gives $h_x^2+h_z^2-2h_y^2\ge1/2$, with a transverse loss at most $1/8$. The weight $|h-T|$ has integrable negative logarithm on the block.

The transverse width is successively $vh$, $1/2$, $1/2-v(h-1/2)$, $vh-1/4$, $1/2$ and $1-2v(h-1/2)$. The five interior breakpoints are $1/(2v)$, $1/2$, $T$, $3/(4v)$ and $1/2+1/(4v)$. To see the upper-band widths, on the positive side intersect $(1/8,3/8)$ with
$$
  v(h-1/2)/2<d<\min(vh/2,1/2-v(h-1/2)/2)
$$
and reflect in $d=0$. Integrating both bands gives
$$
 a(v)=\frac7{16}-\frac v{16}-\frac5{64v}.
$$
This is maximized at $v=\sqrt5/2$. The two-dimensional block alone therefore gives coefficient $2\sqrt{\log(16/(7-\sqrt5))}=2.201377150645\ldots$.

## Five secondary pairs with a common cutoff

Take six torus coordinate pairs. In the primary pair use exactly the preceding ordinary polygons, the nine projected cells for the second part, and the cells above the gap for the third part. Denote the three resulting parts by $P,Q,E$. Their primary time deficit $s_1$ and doubled time variable $h_1$ have their preceding definitions. Fix
$$
 v=85/76,\qquad c=(81/82,1,1,1,1,1),\qquad R=193/54 .
$$
For each secondary ordinary pair use physical coordinates $(h,d+3/8)$ with $(h,d)\in W_v$ and deficit $s=H-h$. Keep the ordinary points with $c\cdot s>R/2$. For each secondary pair of $Q,E$ use all four inverse sheets whose physical doubles are $(2H-h,1/4+d)$ modulo one with $(h,d)\in W_v$. Both added parts have $c\cdot h<R$. These origins align the deficit sums and do not affect internal modular midpoints. [Primary cells of the second part](projected-three-term-block.md#the-set) · [Primary cells of the third part](filling-a-sumset-gap.md#the-added-points)

If two ordinary points sum to an added double, the secondary deficit sum $s_x+s_z$ is congruent to the target $h$ and lies in $(0,2)$. An extra unit would give $h_x+h_z+h=2H-1=1/v$. The ordinate equation gives $d_x+d_z-d\equiv1/2\pmod1$. But (1) implies
$$
  |d_x+d_z-d|\le |d_x|+|d_z|+|d|<v(h_x+h_z+h)/2=1/2 .
$$
Thus $s_x+s_z=h$. The primary ordinary endpoint identity gives the same equality there. The six cutoffs exclude every pair of ordinary endpoints with a midpoint in either added part.

All other mixed exclusions and strict increases of the primary heights use the primary polygons alone. In particular the primary gap excludes sums of types $P+Q,Q+Q$ into the double of $E$. For disjointness, an intersection with $E$ would put its double in $(P\cup Q)+(P\cup Q)$, and the ordinary first-pair exclusion already separates $P,Q$. The all-$Q$ and all-$E$ primary heights therefore apply as before. Add the five secondary heights (2) on $P$ or on the affine doubled coordinates for $Q,E$. All three types now control the common physical multiple four of both endpoint coordinates, since $\|jt\|\le j\|t\|$ for positive integer $j$. On mixed triples take the coefficient of each successive exponential large enough to dominate the bounded lower-level heights, the current nonexponential terms and the twelve squared distances. The first-coordinate strict increase gives a factor greater than $e^2$ at the endpoint whenever the midpoint is of that new type and one endpoint is old. For a midpoint of an old type, the new endpoint already dominates. This gives a fixed weighted midpoint inequality on the union. Haar invariance of the doubled map and (2) give the required logarithmic integrability. [Detailed mixed inequalities](filling-a-sumset-gap.md#midpoint-triples)

## Exact volume and checks

Let $f$ be the width of $W_v$ above and $f^*(s)=f(H-s)$. Let $o$ be the primary ordinary width in the deficit coordinate and $q,e$ the summed widths of the selected primary sheets for $Q,E$ in the doubled time coordinate. Write $I(g,f,L)$ for the integral of $g(u_1)\prod_{i=2}^6 f(u_i)$ on $c\cdot u<L$. The volume is
$$
 S=\left(\frac12-\frac{5/4}{12}-\frac1{8(5/4)}\right)a(v)^5
       -I(o,f^*,R/2)+[I(q,f,R)+I(e,f,R)]/4 .
$$
The quarter accounts for the primary inverse sheets. With all secondary inverse sheets present, the doubled map preserves their measure. Two rational evaluations give $0.30446144131204<S^{1/6}<0.30446144131205$, hence the stated coefficient $C=2\sqrt{-\log(S^{1/6})}$ by the product-shell projection.

Run `python3 tools/erdos142/check_character_fibers.py` for the exact rational volume by truncated powers and by independent box integration. On the grids of denominators 60 and 120 it checks (2) on 5,307,980 modular midpoint triples and the deficit implication on 10,132,279 endpoint pairs. The new Lean file checks the two real carry contradictions, the integral character lift and the single-band weighted convexity inequality. The full twelve-dimensional transfer is the written argument above. [Exact verifier](../tools/erdos142/check_character_fibers.py) · [Lean declarations](../tools/erdos142/CharacterFibers.lean)
