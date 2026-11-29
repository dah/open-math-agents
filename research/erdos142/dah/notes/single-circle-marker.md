# A five-dimensional construction for three-term progressions

For the ordinary integer extremal function, with natural logarithms,

$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}],
 \qquad 2.13898147417192<C<2.13898147417194 .
$$

The preceding ten-dimensional construction gave $C=2.15854070398420\ldots$. One circle coordinate now distinguishes the two parts. In a mixed progression with a midpoint in the second part, the corresponding doubled coordinate at the second-part endpoint exceeds twice its value at the midpoint. This makes a quadratic height sufficient. The other four coordinates are two copies of the sheared planar set. [Earlier ten-dimensional bound](projecting-the-sheared-primary.md) · [Planar construction and its proof](sheared-transverse-fibers.md)

## The two parts

Write $\mathbb T=\mathbb R/\mathbb Z$ and work in $\mathbb T\times(\mathbb T^2)^2$. Use the ordinary planar set $O$ defined in the cited construction, with $v=52/49$, $\delta=7/160$, and inward margin $10^{-8}$. Its time coordinate is $h$, its physical ordinate is $b=d+2\delta h$, and its time deficit is $s=H-h$ for $H=(1+1/v)/2$. Set

$$
 \tau=(2H,\tfrac12+2\delta(2H-1))\pmod1,\qquad
 c=71/50,\quad R=221/125,\quad \epsilon=10^{-8}.
$$

Take these disjoint open pieces, discarding the finitely many planar subdivision boundaries as in $O$.

- In $P$ the first coordinate is $x\in(0,1/2)$ and both planar coordinates lie in $O$. Require $cx+s_1+s_2>R/2$.
- In $Q$ the first coordinate is $(1+u)/2$ for $\epsilon<u<1/2$. A planar coordinate $z_i$ may be any inverse sheet with $2z_i=\tau-o_i$ for $o_i\in O$. Using the time $h_i$ of $o_i$, require $cu+h_1+h_2<R$.

The planar deficit identity used here is $s_x+s_z=h_y$ whenever two ordinary planar points add to a target $\tau-o_y$. Indeed $s_x+s_z$ is congruent to $h_y$ modulo one and lies in $(0,2)$. If it equaled $1+h_y$, then $h_x+h_z+h_y=2H-1=1/v$. Substitution into the ordinate equation gives $d_x+d_z+d_y\equiv1/2\bmod1$, whereas the three cone inequalities $2|d|<vh$ give $|d_x+d_z+d_y|<1/2$. [Planar deficit and distance inequalities](sheared-transverse-fibers.md#the-twelve-dimensional-transfer)

## The marker and the height

Take any modular midpoint triple. If its midpoint is in $Q$ and both endpoints are in $P$, their first coordinates have ordinary sum equal to the midpoint's $u$: both sides represent the same residue in $(0,1)$. In each planar pair the deficit identity holds. Adding the endpoint cutoff inequalities therefore gives $cu+h_1+h_2>R$ at that midpoint, contrary to its definition.

Suppose instead one endpoint is old, with first coordinate $x$, and the other is new, with first coordinate $(1+w)/2$. A new midpoint with doubled coordinate $u$ requires $x+(1+w)/2\equiv u\bmod1$. The left side lies in $(1/2,5/4)$ and $u\in(\epsilon,1/2)$, so $x+(1+w)/2=1+u$. Since $x<1/2$, this gives $w>2u$ and

$$
                         w^2-2u^2>2\epsilon^2 .
$$

On $P$ use the height $x^2$ plus the two ordinary planar heights. On $Q$ use $K+Mu^2$ plus the same planar heights evaluated at $o_1,o_2$. Let $B_0\ge1$ bound the full ordinary height and the sum of the two nonnegative planar heights on either part. Take $K=4(B_0+1)$ and $M=4K/\epsilon^2$. For an old midpoint with a new endpoint, the surplus (endpoint heights minus twice the midpoint height) is at least $K-2B_0$. For a new midpoint with exactly one new endpoint, it exceeds $2M\epsilon^2-K-2B_0$. These fixed margins control the five bounded squared torus distances in every mixed case.

In an all-old triple the first coordinates have their ordinary real midpoint. In an all-new triple the first coordinates lie within an interval of length $1/4$, and their doubles $u$ consequently have their ordinary midpoint. The square surplus in each case is half the squared difference of the corresponding real endpoint coordinates. The two planar inequalities apply on $P$ to the physical points and on $Q$ to $o_i=\tau-2z_i$. Since $\|jt\|_{\mathbb T}\le j\|t\|_{\mathbb T}$ for positive integers $j$, both parts control the same multiple four of the physical endpoint difference. The primary weight is one. The two planar pairs have the positive weights with integrable negative logarithm already proved for $O$; restrictions and pullback by the doubling map retain integrability. Thus there are bounded heights and a fixed constant $D$ such that on every midpoint triple the sum of the five weighted squared endpoint distances is at most $D$ times the surplus.

## Volume and integer bound

Let $f(h)$ be the ordinary transverse width of $O$, let $f^*(s)=f(H-s)$ on $[0,H]$, and extend each by zero elsewhere. Put $a=\int f=3099332691157/10192000000000$. For a first-coordinate density $g$ define

$$
 I(g,f,T)=\int_{ct+h_1+h_2<T}g(t)f(h_1)f(h_2)\,dt\,dh_1\,dh_2 .
$$

In the old part the first-coordinate density is $g_P=1_{(0,1/2)}$. In the new part it is $g_Q=\tfrac12\,1_{(\epsilon,1/2)}$ in the doubled variable $u$. All inverse sheets of each new planar pair are present, so normalized Haar measure pushes forward to ordinary Haar measure there. The exact five-dimensional volume is

$$
 S=\frac{a^2}{2}-I(g_P,f^*,R/2)+I(g_Q,f,R)
 =\frac{5029391555349120603061418643441089192798081401628420843}
 {87779246953125000000000000000000000000000000000000000000}.
$$

The ordinary part contributes $0.0382007198802950\ldots$ and the new part $0.0190951869532970\ldots$. In $n$ copies of the block, the bounded sum of coordinate heights concentrates in an interval of length $O(\sqrt n)$ on three quarters of the product measure by Chebyshev. The sum of the negative logarithms of the weights is $O(n)$ on another three quarters. Pigeonholing their intersection into height intervals of width proportional to $\eta^2$ gives a shell of measure $\gg S^n\eta^2/\sqrt n$. For every midpoint triple its quadrupled endpoint difference lies in a union of weighted balls of total measure at most $(D_1\eta/\sqrt n)^{5n}$ for a constant $D_1$. This follows by rounding the negative log weights up in base two, summing over their $e^{O(n)}$ possible lists, and scaling the ordinary $5n$-ball. [Weighted shell and ball argument](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

Choose $\eta=c_0\sqrt n\,N^{-1/(5n)}$ with fixed sufficiently small $c_0$. For a uniform torus direction, a union bound over the at most $N$ positive integer endpoint differences gives a direction for which all their quadrupled multiples avoid these balls. A uniform translate then samples a progression-free subset of $[0,N)$ of expected size $\gg N\sqrt n\,S^nN^{-2/(5n)}$. Taking $n$ nearest $\sqrt{2\log N/(5\log(1/S))}$ gives the claimed prefactor and $C=2\sqrt{(2/5)\log(1/S)}$. The lower bound leaves the fixed-three asymptotic equivalent open.

## Verification

Run `python3 tools/erdos142/check_single_marker.py`. It evaluates the volume as a rational by two different methods, convolution of jumps and integration over box faces. It directly tests the marker identities on six cyclic grids of orders 23 through 200, with 9,148 all-old triples, 2,251 all-new triples, 4,441 ordinary-endpoint sums at a new midpoint, and 2,168 mixed endpoint comparisons at a new midpoint. The planar verifier independently checks 5,434,098 midpoint triples and 9,451,242 qualifying sums at grid order 120. The Lean file verifies the two modular marker implications, the strict square surplus, and the ordinary square identity. [Exact volume and grid verifier](../tools/erdos142/check_single_marker.py) · [Planar verifier](../tools/erdos142/check_sheared_fibers.py) · [Lean marker proof](../tools/erdos142/SingleMarker.lean)
