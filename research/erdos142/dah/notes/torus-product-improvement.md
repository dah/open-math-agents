# A ten-dimensional block that improves the three-term lower bound

29 November 2026. For the ordinary extremal function on the interval we obtain

$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-2\sqrt{\log(1/A_{10})\log N}],
 \qquad 0.29587786869<A_{10}<0.29587786871 .
$$

The coefficient of $\sqrt{\log N}$ is between $2.20708723480$ and $2.20708723488$. The previous two-dimensional block gives $2.2070934028\ldots$. Its entire class with two consecutive time bands, moving centers and unequal antipodal arc widths has area at most $0.295876288660325$. The new normalized area strictly exceeds that upper bound. These are lower estimates for the integer problem. [Two-dimensional block and class bound](torus-lower-bound.md#how-much-can-two-consecutive-bands-improve-the-area) · [Original torus construction of Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/html/2406.12290v1)

## Where a midpoint forces both endpoints into a short interval

Use the untrimmed block $U\subset\mathbb T^2$ with slope $v=\sqrt{3/2}$ and area $a=(6-\sqrt6)/12$. Write $(t,b)$ for its unit-torus coordinates, and use $L=1/3$. Consider the open triangle $W$ of sum coordinates $(r,b)$ given by

$$
 h=2/3-r,\qquad 0<h<L,\qquad |b-1/4|<vh/2 .
$$

If $x,z\in U$ and $x+z=(r,b)\in W$, then both endpoints lie on the high band and their time deficits $s_x=5/6-t_x$, $s_z=5/6-t_z$ satisfy $s_x+s_z=h$.

Indeed $y=((1+r)/2,b/2)$ lies on the high sheet centered at $1/8$. Its time exceeds $2/3$, where the descending boundary gives transverse radius $vh/4$. Since $2y=x+z$ on the torus, the no-upward-wrap property gives $t_x+t_z\ge1+r>4/3$. A low endpoint would make the sum less than $1/2+5/6=4/3$. The time congruence and the upper bound $t_x+t_z<5/3$ now force equality $t_x+t_z=1+r$, proving the deficit identity. At any high time with deficit $s$, the transverse width is at most $2vs$. [Source of the no-upward-wrap inequality](torus-lower-bound.md#midpoints-on-the-torus)

## Two parts of the block

Use five ordered pairs of torus coordinates. In the first four pairs define $D\subset U^4$ by requiring all four times high and $\sum_{i=1}^4 s_i\le HL/2$, where $H=29/12$. The ordinary part is
$$
 P=(U^4\setminus D)\times U.
$$
For the second part $Q$, require the doubles of each of the first four pairs to lie in $W$ and $\sum_{i=1}^4h_i\le HL$. Use every inverse image under doubling. Require the last pair to lie in the open rectangle
$$
 R=(0,1/2)\times(5/6,11/12).
$$
The last coordinate of every point in $U$ is less than $3/4$, so $P$ and $Q$ are disjoint.

For a modular midpoint $x+z=2y$ with $y\in Q$, both endpoints must lie in $Q$ if all three points lie in $P\cup Q$. If both endpoints were in $P$, their four deficit sums would add to $\sum h_i\le HL$ by the triangle property. At least one endpoint would belong to the deleted set in its first four pairs. If precisely one endpoint and the middle were in $Q$, the last coordinate of the remaining endpoint would have to lie in $(3/4,1)$ because $2(5/6,11/12)-(5/6,11/12)\subset(3/4,1)$ for pointwise doubling. This is outside the transverse support of $U$.

## Exact volume

Put
$$
 I_m(H)=\int_{[0,1]^m,\,\sum x_i\le H}\prod_{i=1}^m x_i\,dx .
$$
Integrating on the full positive simplex gives $H^{2m}/(2m)!$. Inclusion-exclusion over coordinates exceeding one, translation by one in those coordinates, and expansion of the factors $1+x_i$ give
$$
 I_m(H)=\sum_{j=0}^{\min(m,\lfloor H\rfloor)}(-1)^j\binom mj
 \sum_{k=0}^j\binom jk\frac{(H-j)^{2m-j+k}}{(2m-j+k)!}.
$$
These monomial integrals also follow by successive one-dimensional integration. In $W$, a slice with deficit $h$ has width $vh$. Doubling preserves Haar probability on the torus. In $U$, the width at high deficit $s$ is at most $2vs$. Hence
$$
 q:=\mu(Q)=\frac{v^4 L^8}{24}I_4(H)
 =\frac{21041445101}{80886863266578432},\qquad
 \mu(D)\le d_0:=(2v)^4L^8 I_4(H/2)
 =\frac{166728283487}{269622877555261440}.
$$
The new volume is at least $S=a^5+q-a d_0$, and $A_{10}=S^{1/5}$. The inequality $q>a d_0$ gives the improvement over five independent copies of $U$. The checker evaluates the two integrals by inclusion-exclusion and independently by integrating the truncated polynomials one coordinate at a time. It isolates $\sqrt6$ using integer squares and compares rational fifth powers to give the displayed interval for $A_{10}$. Run `python3 tools/erdos142/check_product_simplex.py`. [Exact verifier](../tools/erdos142/check_product_simplex.py)

Lean 4.33.1 checks the lift from the triangle to the high sheet, the endpoint classification, the sum-of-deficits implication, and the fifth-power comparison using the stated rational volumes. The public replay builds these declarations with warnings treated as errors and audits their axioms. The volume integrals and projection are proved here in writing. The idea of inserting an exceptional part into a product was suggested by Hametner and Tyrrell's construction over finite fields. Their result concerns finite solution-free sets. The triangular region and the weighted height here give the ordinary integer bound. [Lean declarations](../tools/erdos142/TorusProduct.lean) · [Replay](../tools/erdos142/check_torus_lean.py) · [Hametner and Tyrrell, §3](https://arxiv.org/pdf/2606.12194#page=6)

## Height and projection to the integer interval

On $P$ take the sum of the five bounded heights $F$ of the two-dimensional block. It lies in $[0,45]$. Assign weight one to each time coordinate and $|t_i-1/2|$ to its transverse coordinate. On $Q$ take 100 plus the sum of the squared ordinary coordinates of the four doubled points in $W$ and of the last point in $R$. Set all ten weights to one there. Call the resulting function $G$. It is bounded by 110.

Writing $\|b\|$ for distance to the nearest integer, every modular midpoint triple in $P\cup Q$ satisfies
$$
 \sum_{j=1}^{10} w_j(x)^2\|2(z_j-x_j)\|^2
 \le32\,[G(x)+G(z)-2G(y)] .
$$
For three points in $P$, apply the two-dimensional weighted inequality in each pair, using $\|2b\|\le2\|b\|$. For three points in $Q$, the doubled pairs lift to ordinary midpoints since each coordinate range of $W$ has width less than $1/2$. The last pair also lifts ordinarily on $R$. For any remaining triple the midpoint is in $P$ and at least one endpoint in $Q$. The surplus is then at least $100-2\cdot45=10$, while the left side is at most $10/4$. All weights are positive almost everywhere, and each $\max(0,-\log_2 w_j)$ has finite integral. For the transverse weights this follows from integrability of $-\log|t-1/2|$ on the unit interval. [Two-dimensional weighted inequality](torus-lower-bound.md#a-bounded-height-on-the-untrimmed-block)

Take a product of $n$ copies of $P\cup Q$ with the normalized uniform distribution. Markov's inequality bounds the total of all $\lceil-\log_2 w_j\rceil$ by $Kn$ on at least three quarters of the mass for some fixed integer $K$. Chebyshev's inequality for the sum of the $n$ independent bounded heights puts at least three quarters of the mass in an interval of length $O(\sqrt n)$. The intersection has mass at least one half. A bucket of width $\delta^2/64$ in this interval gives a shell of ambient measure $\gg S^n\delta^2/\sqrt n$, for $0<\delta<1$.

The doubled endpoint difference of every modular midpoint triple in the shell belongs to a union of at most $\binom{(K+10)n}{10n}$ ellipsoids. Their weights are $2^{-b_j}$ with nonnegative integer $b_j$ and $\sum b_j\le Kn$. Taking nearest representatives bounds the measure of each by $2^{Kn}\pi^{5n}\delta^{10n}/(5n)!$. Thus the union has measure at most $(C\delta/\sqrt n)^{10n}$ for an absolute $C$ fixed by this block. Choosing $\delta=c\sqrt n\,N^{-1/(10n)}$ with sufficiently small fixed $c$ makes this measure less than $1/N$.

For a uniform torus direction $\theta$, all $2j\theta$ with $1\le j\le N$ are individually uniform. There exists a direction whose indicated multiples all avoid the union of ellipsoids. Averaging the translation of the shell then gives an ordinary three-term-free set of integers of size
$$
 \gg N\sqrt n\,S^n N^{-1/(5n)} .
$$
Choosing $n$ nearest to $\sqrt{\log N/(5\log(1/S))}$ gives the asserted lower bound. The integer problem still requires an upper estimate close enough to determine an asymptotic equivalent.
