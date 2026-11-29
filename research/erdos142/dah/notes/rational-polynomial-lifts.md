# Counting rational polynomials in the Rankin construction

A subsequent prime-factor argument improves the exponent of $k$ to $29/80$. [Proof and checks](prime-polynomial-lifts.md)

Let $k\ge3$ be fixed as $N$ tends to infinity, and write $n=\lceil\log_2 k\rceil$. There are coefficients $C_k$ such that

$$
 r_k(N)\gg_k N(\log N)^{1/(2n)}\exp[-C_k(\log N)^{1/n}],
 \qquad C_k\le k^{3/8}(\log(2k))^{O(1)}.
$$

The previous two-grid argument gave $k^{9/20+o(1)}$ and O’Bryant’s construction gives $k^{1/2+o(1)}$ in this normalization. Here the fine grid identifies a finite family of rational polynomials before the coarse grid is chosen. The bound on $C_k$ concerns its dependence on the progression length. An asymptotic equivalent in $N$ remains open. [Earlier proof and normalization](polynomial-circle-lifts.md) · [O’Bryant, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59)

## Distinct values and rank

Put $v=\log(2k)$. There is an absolute $A$ such that, for sufficiently large $k$ and $1\le D\le\sqrt k/v^A$, **every nonconstant rational polynomial of degree at most $D$ takes at least $k/3$ distinct values** on $0,\ldots,k-1$.

For such a polynomial $f$ of degree $e$ count the ordered pairs $f(i)=f(j)$ in the square. Factor $f(X)-f(Y)$ over $\mathbb Q$. No rational linear component is vertical, and a line $Y=aX+b$ implies the polynomial identity $f(aX+b)=f(X)$. Leading coefficients give $a=1$ or $a=-1$. A translation symmetry must have $b=0$ by the next coefficient. Two different reflection symmetries would compose to a nonzero translation. The lines thus contribute at most $2k$ pairs.

For an irreducible component of degree $h\ge2$, the integral-point theorem of Binyamini, Cluckers and Novikov bounds its contribution by $C h^2 k^{1/h}v^\kappa$ with absolute constants. For $h\le v$ sum $h^2\le vh$ over these components and use $k^{1/h}\le\sqrt k$. For $h>v$, use $k^{1/h}<\mathrm e$ and $\sum h^2\le e^2$. The total count is at most

$$
 2k+C'(Dv\sqrt{k}+D^2)v^\kappa .
$$

Taking $A>\kappa+2$ makes this at most $3k$ for all sufficiently large $k$. The sum of the value multiplicities is $k$, so Cauchy–Schwarz gives the claim. The cited theorem applies to integral curves over $\mathbb Q$, including components which split after a field extension. [Binyamini, Cluckers and Novikov, Theorem 2, equation (27)](https://arxiv.org/pdf/2302.04209v2#page=7) · [Independent affine-curve estimate of Binyamini, Cluckers and Kato, Corollary 8](https://arxiv.org/pdf/2401.03982#page=11)

Color the $k$ indices with fewer than $k/3$ colors. For $1\le e\le D$ the rows

$$
 (i-j, i^2-j^2,\ldots,i^e-j^e),\qquad i,j\text{ of the same color},                \tag{1}
$$

have rank $e$ over $\mathbb Q$. A rational vector in their nullspace would give a polynomial with zero constant coefficient, constant on every color class. A nonzero vector would contradict the distinct-value bound.

## The finite family and the two grids

Set $M=\lfloor\sqrt k\rfloor$, $L=DM$, $b=L!$ and $H=(4k)^{3D^2+3D}$. Use circle grids with $P_0=4H$ and $P_1=32kbP_0H$ equal open cells. In the fine grid consider all cell words traced at the $k$ integer indices by real polynomials of degree at most $D$ modulo one. Their number is at most

$$
 W_1=[6P_1(D+1)k^{D+1}]^{D+1}.
$$

Indeed the coefficients in the binomial basis may be reduced modulo one. The cell of a value changes across one of $O(P_1(D+1)k^{D+1})$ affine hyperplanes in the coefficient cube, and their arrangement gives the bound. [Cell-word count and conditional deletion argument](polynomial-circle-lifts.md#counting-the-possible-sequences-of-cells)

For the coarse grid use a smaller family. For each $1\le e\le D$, take any nonsingular $e$-row matrix $B$ from (1), now allowing all pairs of indices. Take any integer column $m$ with $|m_i|\le 2Dk^D$. Form the polynomial $R$ with constant term zero and coefficient column $B^{-1}m$ in the ordinary monomial basis. There are at most $D k^{2D}(4Dk^D+1)^D\le H^2$ such choices. Each $R(j)$ has denominator dividing $q=|\det B|\le D!k^{D^2}\le H$. For each $R$ include the coarse cell words of $u+R(j)$ at all translations $u$ which avoid cell boundaries. At most $kP_0+1$ different words occur per $R$ because only the translation varies. Thus $W_0=H^2(kP_0+1)$ bounds the number of coarse words.

Retain cells independently with probabilities $\rho_i=\exp[-\log(4kW_i)/(r_i-1)]$, where $r_0=M$ and $r_1=\lceil k/4\rceil$. For any fixed point conditional on its cell being retained, the chance of retaining an entire listed word with at least $r_i$ distinct cells is at most $W_i\rho_i^{r_i-1}=1/(4k)$. Use independent choices for the two grids. Trim a margin $1/(8kP_0)$ from each end of every coarse cell and discard $\|bt\|\le1/k$. These deterministic deletions cost at most $1/(4k)+2/k$ in measure. Integrating the conditional estimate over points shows that there is a choice for which neither grid retains a prohibited word and their trimmed intersection $T$ has measure

$$
 s\ge (1-3/k)\rho_0\rho_1(1-1/(2k)).
$$

Indeed the expectation of the surviving measure multiplied by the indicator of both exclusions is at least this expression. Fine boundaries have measure zero. The remaining set is open if the trim endpoints are discarded.

## Why the folded coordinates are polynomial

Suppose a real polynomial $P$ of degree $1\le e\le D$ takes all $k$ values modulo one in $T$. Subtract an integer-coefficient polynomial to put its nonconstant monomial coefficients $a_1,\ldots,a_e$ in $[0,1)$. This preserves all modular values at integer indices. The fine cell word uses fewer than $r_1$ cells. By the rank assertion there are $e$ independent same-cell rows $B$. For each row its value on the coefficient column $a$ lies within $1/P_1$ of an integer. Thus $Ba=m+z$, where $|m_i|\le2Dk^D$ and $|z_i|<1/P_1$.

Write $P(j)=u+R(j)+E(j)$ with $u=P(0)$, where $R$ has column $B^{-1}m$ and $E$ has column $B^{-1}z$. Since $|\det B|\ge1$ and each cofactor has absolute value at most $(e-1)!k^{e(e-1)}$, for $0\le j<k$ we have

$$
 |E(j)|\le e^2(e-1)!k^{e^2}/P_1\le H/P_1.
$$

This is less than the coarse trim margin. The translated rational values $u+R(j)$ therefore occupy exactly the same **untrimmed** coarse cells as the original points, including at the circular seam. This is one of the listed coarse words, so it uses fewer than $M$ cells. Distinct residues of $R(j)$ have circular distance at least $1/q\ge1/H$, greater than a coarse cell width. There are fewer than $M$ distinct residues among the $k$ values.

Among the first $L+1$ indices there are consequently $e+1$ nodes $i_0,\ldots,i_e$ with identical residues. Interpolate $R-R(i_0)$ there. Its node values are integers. The absolute Lagrange denominator at a node $i$ divides $i!(L-i)!$, since the differences on either side form subsets of $1,\ldots,i$ and $1,\ldots,L-i$. It therefore divides $L!$. This proves $b(R(j)-R(i_0))\in\mathbb Z$ at every integer $j$.

The real numbers $b(u+R(i_0)+E(j))$ now represent $bP(j)$ modulo one and lie in an interval of diameter at most $2bH/P_1<1/k$. The cut prevents that interval from crossing an integer between any two of these values. They have a common floor, and subtracting it gives a polynomial of degree at most $e$ with values $\{bP(j)\}$ at every index. Constants lift directly. In particular the argument preserves the actual degree bound at every stage.

## Cost and the interval estimate

We have $\log W_0=O(D^2v)$, $\log b\le L\log k$ and $\log W_1=O(D^3v+D^2Mv)$. With these thresholds this gives

$$
 a_D=-\log s\ll\frac1k+\frac{D^2 v}{M}+\frac{D^3v+D^2 Mv}{k}
       \ll \frac{D^2\log(2k)}{\sqrt k}.                                            \tag{2}
$$

Use the better of (2) and the ordinary interval with $a_D=D\log 2$ at each degree $D=1,2,4,\ldots,2^{n-2}$. The polynomial-shell transfer and its dimension optimization give the exponent coefficient $n(2^{n-1}\prod_D a_D)^{1/n}$ and the prefactor $(\log N)^{1/(2n)}$. [Transfer proof and optimization](polynomial-circle-lifts.md#transferring-a-polynomial-lift-to-integer-sets)

Compared with the all-interval coefficient, the logarithm of the ratio is bounded above by

$$
 \frac1n\sum_{0\le j\le (\log_2 k)/2-A\log_2 v}
 \left(-\tfrac12\log k+j\log2+O(\log v)\right)
 =-\tfrac18\log k+O(\log v).
$$

Indeed summing to $(\log_2 k)/2$ gives the area of the linear summand and an $O(1)$ rounding error after division by $n$. The deleted $O(\log v)$ final summands each have absolute size $O(\log v)$ before that division. The all-interval coefficient has logarithm $(\log k)/2+O(\log v)$, giving the claimed $3/8$.

## Verification

Run `python3 tools/erdos142/check_rational_lifts.py` from the research checkout. It checks all partitions of eight indices at each degree one through three, producing 12036 full-rank cases and 384 explicit nonconstant polynomials in the remaining nullspaces. A separate calculation checks rational recovery at all 1486 independent row selections on seven indices at these degrees. The tests also cover 9801 sets of factorial denominators, 7788 perturbed circle words and the coefficient sum at $k=2^{2m}$ for $1\le m\le400$. All inputs are deterministic. [Exact checker](../tools/erdos142/check_rational_lifts.py)

In the event’s pinned formal-conjectures checkout, run `lake env lean -DwarningAsError=true /absolute/path/to/RationalLifts.lean`. Lean checked the factorial divisibility, the adjugate error identity and the trimmed-cell implication using only propositional extensionality, classical choice and quotient soundness. The lattice-point estimate is the cited theorem. The deduction of the circle measure and the exponent coefficient is the written argument above. [Lean declarations](../tools/erdos142/RationalLifts.lean)
