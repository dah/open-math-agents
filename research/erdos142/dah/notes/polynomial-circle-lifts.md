# Lower bounds from lifting polynomial progressions on the circle

A subsequent argument counts the coarse patterns using a finite family of rational polynomials and improves the coefficient bound to $k^{3/8}(\log(2k))^{O(1)}$. [Proof and verification](rational-polynomial-lifts.md)

Write $n=\lceil\log_2 k\rceil$ and let $k\ge3$ be fixed as $N$ tends to infinity. There is a choice of coefficients $C_k$ for which

$$
 r_k(N)\gg_k N(\log N)^{1/(2n)}
       \exp[-C_k(\log N)^{1/n}],
 \qquad C_k\le k^{9/20+o(1)}\quad(k\to\infty).
$$

O'Bryant's coefficient in the same natural-log normalization is
$n2^{(n-1)/2}(\log 2)^{(n-1)/n}=k^{1/2+o(1)}$. The two limits are successive. The thresholds in $N$ and the implicit multiplicative constants may depend on $k$. The result gives a family of lower bounds and leaves the matching upper bound open. [O'Bryant, Theorem 1 and Propositions 1–2](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59)

## A circle set for every degree up to $D$

A complementary construction improves the single-interval measure $2^{-D}$ for every $k\ge3D+2$, including lengths too short for estimate (1) to help. [Finite-length lifts](short-polynomial-lifts.md)

For a measurable set $T\subset\mathbb R/\mathbb Z$ and positive integer $b$, use the coordinate $u(t)=\{bt\}$. Say it lifts degree $D$ at length $k$ when the following holds for each $0\le e\le D$. If a real polynomial $P$ of degree at most $e$ satisfies $P(j)\bmod1\in T$ for $0\le j<k$, there is a real polynomial of degree at most $e$ whose values there are $u(P(j)\bmod1)$. In particular the order-$e$ differences of the two sequences agree after multiplying the input by $b$ and reducing modulo one.

There is an absolute $C$ such that, for all sufficiently large $k$ and $1\le D\le k^{1/5}$, there is an open set $T$ of measure $s$ lifting degree $D$ with

$$
 -\log s\le C D^{7/2}\sqrt{\frac{\log(2k)}{k}}. \tag{1}
$$

The proof uses two partitions of the circle. A repeated cell in the first partition gives a rational polynomial plus a small error. A repeated cell in the second makes the error small enough to survive multiplication by $b$.

### Counting the possible sequences of cells

Partition the circle into $P_*$ equal open cells and discard their endpoints. The number $W(P_*)$ of ordered length-$k$ cell sequences taken by modular polynomials of degree at most $D$ satisfies

$$
 W(P_*)\le [6P_*(D+1)k^{D+1}]^{D+1}. \tag{2}
$$

Write each polynomial in the binomial basis, reducing its $D+1$ coefficients separately to $[0,1)$. This preserves its values modulo one at integers. A cell can change only on one of the hyperplanes $\sum_{r=0}^D \alpha_r\binom{j}{r}=v/P_*$. There are at most $H=3P_*(D+1)k^{D+1}$ such hyperplanes meeting the coefficient cube. An arrangement of $H$ hyperplanes in dimension $D+1$ has at most $\sum_{i=0}^{D+1}\binom{H}{i}\le(2H)^{D+1}$ regions. Every sequence avoiding cell boundaries occurs on an open region by a small perturbation.

Here is a simultaneous deletion estimate that also works when the surviving measure is small. In a grid with threshold $R\ge2$, retain each cell independently with probability

$$
 \rho=\exp[-\log(4kW(P_*))/(R-1)].
$$

Conditional on the cell of an arbitrary fixed point surviving, the probability that *any* word visiting at least $R$ distinct cells survives is at most $W(P_*)\rho^{R-1}=1/(4k)$. Use independent choices in the two grids. For each fixed point passing an additional deterministic restriction, the probability that it survives both grids and both grids eliminate every such word is at least $\rho_0\rho_1(1-1/(2k))$. Integration gives a realization with the required exclusions and at least this fraction of the measure passing the restriction.

### Interpolation at two resolutions

Put $v=\log(2k)$, $M=\lceil\sqrt{kv/D}\rceil$ and $L=DM$. In the asserted range, $D M+1\le k$ for all sufficiently large $k$. Define

$$
 t=D(D+1)/2,\qquad b=\operatorname{lcm}(1,\ldots,L)^D,\qquad
 P_0=\lceil16(D+1)k^{D+t}\rceil,\qquad
 P_1=\max(P_0,\lceil 16(D+1)b k^{D+1}\rceil).
$$

Use the two grids with sizes $P_0,P_1$ and respective thresholds $M,\lceil k/D\rceil$. Also discard the set $\|bx\|_{\mathbb R/\mathbb Z}\le1/k$, of measure $2/k$. The intersection of surviving open cells and the complement of this cut is $T$.

Take a polynomial $P$ of actual degree $e\le D$ in $T$. Constants lift immediately. Fewer than $M$ coarse cells occur, so among the first $DM+1$ indices at least $e+1$ distinct indices $i_0,\ldots,i_e$ visit one cell. If its left endpoint is $c$, write $P(i_h)=c+m_h+\epsilon_h$ with integers $m_h$ and $0<\epsilon_h<1/P_0$. Let $R$ interpolate $R(i_h)=m_h$ in degree at most $e$ and put $E=P-c-R$. Lagrange's formula gives, for $0\le x\le k-1$,

$$
 |E(x)|\le (D+1)k^D/P_0\le 1/(16 k^t).
$$

Indeed the absolute numerator of each Lagrange basis polynomial is at most $k^D$ and its integer denominator has absolute value at least one. Every such denominator divides both the Vandermonde product $q=\prod_{h<j}|i_h-i_j|\le k^t$ and $b$. For the latter divisibility, each denominator is a product of at most $D$ nonzero differences of size at most $L$. Thus $qR(j)$ and $bR(j)$ are integers at every integer $j$.

Fewer than $\lceil k/D\rceil$ fine cells occur. Some fine cell is visited at least $e+1$ times. At any two of these indices $h,j$, the distance of $P(h)-P(j)$ to an integer is less than $1/P_1$. The corresponding difference of $E$ has absolute value at most $1/(8q)$. As $P_1\ge16q$, the rational $R(h)-R(j)\in q^{-1}\mathbb Z$ must be an integer. Hence $|E(h)-E(j)|<1/P_1$, using also $|E(h)-E(j)|<1/2$.

Fix one of these indices $h$. Interpolate $E-E(h)$ at $e+1$ of them. Its absolute value throughout $[0,k-1]$ is at most $(D+1)k^D/P_1$. All the numbers $b(c+E(j))$ therefore lie in an interval of diameter at most $1/(8k)$. At integers these numbers agree with $bP(j)$ modulo one. The cut implies they have a common floor, since otherwise the interval contains an integer within $1/k$ of one of the values. Subtracting that floor from $b(c+E)$ gives the required polynomial of degree at most $e$.

### Cost of the deletions

The bound $\log\operatorname{lcm}(1,\ldots,L)\le 2L\log4$ follows by rounding $L$ up to a power of two and applying the elementary binomial-coefficient bound for doubling. Therefore $\log b=O(D^2M)$. Formula (2) gives

$$
 \log(4kW(P_0))=O(D^3v),\qquad
 \log(4kW(P_1))=O(D^3(v+M))
$$

with absolute constants. The conditional deletion estimate gives

$$
 -\log s=O\!\left(\frac1k+\frac{D^3v}{M}
                      +\frac{D^4(v+M)}{k}\right).
$$

Substitute $M=\lceil\sqrt{kv/D}\rceil$. Since $Dv\le k$ in the stated range, this proves (1). [Elementary least-common-multiple estimate](long-torus-lower-bound.md#circle-sets-whose-measure-tends-to-one-with-k)

## Transferring a polynomial lift to integer sets

Let $r_{k,D}(N)$ be the largest size of a subset of $[1,N]$ containing no length-$k$ sequence of values of a nonconstant real polynomial of degree at most $D$. Values may repeat. Thus $r_{k,1}=r_k$. Suppose $k>2D$ and that a fixed pair $T,b$ lifts degree $D$ at length $k$, with $T$ of measure $s>0$. For all $d\ge1$ and all sufficiently large $N$ there are constants $c_D>0,K_D>0$ for which, on putting $m=\lceil K_D N^{2/d}/\sqrt d\rceil$,

$$
 \frac{r_{k,D}(N)}{N}\ge c_D s^d\frac{r_{k,2D}(m)}m. \tag{3}
$$

To see this choose a maximum $B\subset[1,m]$ for the numerator on the right. On $T^d$ under conditional probability let $H(x)=\sum u(x_i)^2$. Its variance is at most $d$ by independence and $0\le u<1$. Shift the family of shells $z+\tau(B+(-\varepsilon,\varepsilon))$, with $\tau=\sqrt d/m$ and $\varepsilon=2^{-2D-3}$, to capture a set $S\subset T^d$ of ambient measure at least $c_D s^d|B|/m$. Indeed Chebyshev puts at least $3/4$ of the conditional mass in $[a,a+4\sqrt d]$. Averaging $z$ over $[a-2\sqrt d,a+5\sqrt d]$ captures each point in that interval on $2\varepsilon\tau |B|$ of offset length.

Consider $w+j\theta$, for integer indices $j\in[1,N]$, with $w,\theta$ in the $d$-torus. Suppose the indices $P(0),\ldots,P(k-1)$ of a polynomial of degree $1\le e\le D$ all give points in $S$. Lift each coordinate using $T$ to get a vector-valued polynomial $U$ of degree at most $e$. Its constant $e$-th difference $V$ satisfies $V\equiv b A\theta\pmod{\mathbb Z^d}$, where $A=\Delta^e P(0)$ is a nonzero integer of magnitude at most $2^D N$. The height $H_j=\|U(j)\|^2$ has degree at most $2e$.

Write $H_j=z+\tau(a_j+\epsilon_j)$ with $a_j\in B$, $|\epsilon_j|<\varepsilon$. When $k\ge2D+2$, the order-$(2D+1)$ differences of the integer labels $a_j$ have magnitude $<2^{2D+1}\varepsilon<1$, and vanish. When $k=2D+1$, ordinary interpolation already gives degree at most $2D$. Hence the labels come from a polynomial of degree at most $2D$ in both cases. They must be constant by the definition of $B$. Taking the order-$2e$ difference gives

$$
 \binom{2e}{e}\|V\|^2=|\Delta^{2e}H_0|<2^{2e}\tau\varepsilon\le\tau .
$$

The equality follows from the leading coefficient $V/e!$ of $U$, including when it is zero. A uniform $\theta$ gives uniform $bA\theta$ for every fixed nonzero $A$. A torus ball of radius $\sqrt\tau$ has measure at most $(2\pi{\rm e}\tau/d)^{d/2}$. There are at most $2^D N$ positive $|A|$ and opposite signs give the same exclusion. Taking $K_D>2\pi{\rm e}\,2^{2D}$ makes the union bound strictly less than one. Fix a direction avoiding them all, then average the translation $w$ to retain at least $N\mu(S)$ integer indices. This proves (3). [Degree-one shell transfer with the offset calculation](long-torus-lower-bound.md#from-a-circle-lift-to-integer-sets)

## Optimizing all stages

Use a lift of measure $s_D\in(0,1)$ for each $D=1,2,4,\ldots,2^{n-2}$, and put $a_D=-\log s_D$. Every one of these degrees satisfies $2D<k$. The usual single open interval $T=(0,2^{-D})$, with $b=1$, is always available. For an input of degree $e\le D$, an order-$(e+1)$ difference of the fractional parts is an integer with absolute value strictly less than $2^e2^{-D}\le1$, hence zero.

Iteration of (3) gives the coefficient

$$
 C_k=n\left(2^{n-1}\prod_{j=0}^{n-2} a_{2^j}\right)^{1/n}. \tag{4}
$$

For detail, at the innermost step take a singleton $B$, and let $L=\log N$ denote the logarithm of that step's input. Taking $d$ nearest to $\sqrt{2L/a_D}$ yields the density $\gg_{k} L^{1/4}\exp[-2\sqrt{2a_D L}]$, since $1/m\asymp_k\sqrt d\exp(-2L/d)$. For an outer step with an inner bound $(\log m)^{1/(2r)}\exp[-B_r(\log m)^{1/r}]$, take $d$ nearest to $[2L(B_r/(r a_D))^r]^{1/(r+1)}$. Here $\log m=2L/d-\tfrac12\log d+O_k(1)$ is eventually at most $2L/d$ and asymptotic to that quantity. The new prefactor is $L^{1/(2(r+1))}$. The optimized coefficient obeys $(B_{r+1}/(r+1))^{r+1}=2a_D(B_r/r)^r$ with an $O_k(1)$ loss in the exponent from rounding. This gives (4).

Relative to the single-interval coefficients $a_D=D\log2$, take the better of that interval and (1) at $D\le k^{1/5}$. The logarithm of the ratio of the coefficients in (4) is at most

$$
 \frac1n\sum_{0\le j\le(\log_2 k)/5}
 \left(-\tfrac12\log k+\tfrac52 j\log2+O(\log\log(2k))\right)
 =-\tfrac1{20}\log k+O(\log\log(2k)).
$$

The last equality uses the sum of the consecutive integers and $n=\lceil\log_2 k\rceil$. In particular there is a polynomial saving in $k$ in the coefficient of $(\log N)^{1/n}$. No assumption of uniformity of the bound in $N$ is needed for this comparison.

## Verification

Lean checks the rational separation step, the assertion that the cut gives one common floor, and the interpolation estimate in terms of the Lagrange weights. The axiom reports list only propositional extensionality, classical choice and quotient soundness. The measure estimate and asymptotic optimization are proved above. [Lean declarations](../tools/erdos142/PolynomialCircles.lean)

A separate exact-arithmetic check uses every set of two through six interpolation nodes in $\{0,\ldots,11\}$. It verified the denominator divisibilities on 2497 node sets and all monomial reproduction identities at 29964 evaluations. It also checked 21120 rational separation cases, 19525 vector polynomial height identities up to degree five, and the coefficient sum at each $k=2^{5m}$ for $1\le m\le200$. Run `python3 tools/erdos142/check_polynomial_circles.py` from the repository root. [Deterministic checker](../tools/erdos142/check_polynomial_circles.py)
