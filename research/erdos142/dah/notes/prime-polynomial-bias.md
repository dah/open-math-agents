# Near-extremal sets with small correlations against polynomial phases

Let $k\ge3$ be fixed and $P$ a large prime. Write $e_P(t)=\exp(2\pi i t/P)$ and $\alpha=r_k(P)/P$, using the ordinary interval extremum. For every sufficiently large $w$ with $w\le P^{1/(200k)}$, there is a set $A\subset\mathbb F_P$ with no nonconstant cyclic $k$-term progression, satisfying

$$
 |A|\ge r_k(P)/w,\qquad
 \max_{\substack{F\in\mathbb F_P[X]\\1\le\deg F\le P^{1/4}}}
 \left|\frac1{|A|}\sum_{x\in A} e_P(F(x))\right|
 \ll_k w^{-(k-2)/2}\bigl(\log(2w)\bigr)^{3/2}.                 \tag{1}
$$

In particular $w$ may tend to infinity arbitrarily slowly. Taking $w=\log\log P$ costs only that factor in the actual extremal cardinality. The test includes every Fourier character and every ordinary polynomial phase on the field through the displayed degree. A companion construction controls a Gowers cube norm at certain progression lengths with a larger loss in cardinality. The asymptotic formula for $r_k$ remains open. [Whole-cycle Gowers norm bound](prime-cycle-uniformity.md)

The proof uses a partition of the circle whose retained cells force each surviving progression into one cell. Shmerkin used progression-free interval families and independent translations in a construction of infinite Salem sets. Here the cell selection, the single-scale comparison with the discrete extremizer, and the estimate for all polynomial phases are given explicitly. [Shmerkin, §2](https://arxiv.org/abs/1510.07596)

## Choosing the cells

Let $Q>k$ be prime and let the $Q$ half-open cells of the circle have length $1/Q$. There is a set $S\subset\mathbb F_Q$ of $m\asymp_k Q^{(k-2)/(k-1)}$ cell indices such that

1. Every circle $k$-progression in the selected union visits just one cell.
2. With $\epsilon=Q^{-(k-2)/(2(k-1))}$, the maximum of $|m^{-1}\sum_{a\in S} e_Q(\ell a)|$ over $\ell\ne0$ is $O_k(\epsilon(\log Q)^{3/2})$.

For a start and a step on the circle, write their representatives multiplied by $Q$ as $a+s,b+t$, with $0\le s,t<1$. The visited indices are $a+jb+e_j$ modulo $Q$ with $e_0=0$ and $e_j=\lfloor s+jt\rfloor\in\{0,\ldots,j\}$. Include in a hypergraph every distinct support of size at least two arising from any $a,b$ and any such bounds on the integer errors, allowing the errors to be chosen independently. Independence in this hypergraph implies property 1. Its definition is invariant under translations.

There are $O_k(Q^2)$ edges of size $k$. Any pair of distinct vertices lies in $O_k(1)$ of these edges. In fact fixing the positions and errors of the pair fixes $a,b$ uniquely. The smaller edges have maximum vertex degree $O_k(1)$. A repeated pair of positions fixes $b$ once the errors are known, and prescribing one vertex and its position then fixes $a$.

Select each vertex independently with probability $p=c_k Q^{-1/(k-1)}$ for a small positive constant $c_k$. Retain only vertices belonging to no fully selected edge, calling the result $S$. Each occupied edge removes at most $k$ vertices. The expected size is between $Qp-O_k(Q^2p^k+Qp^2)$ and $Qp$, so it is $\asymp_k Qp$ with this choice of $c_k$.

Here is a concentration bound including the effect of removing the occupied edges. At each vertex $v$, the $(k-1)$-sets completing it to an edge of size $k$ form a hypergraph of bounded vertex degree, by the pair bound. Color those sets using $O_k(1)$ colors so that each color is a matching, by greedily coloring their bounded-degree intersection graph. In each matching the number of wholly selected sets is a sum of independent Bernoulli variables with mean $O_k(Qp^{k-1})=O_k(1)$. A binomial tail estimate and a union bound over vertices and colors show that, except with probability $Q^{-10}$, each vertex completes at most $C_k\log Q$ such sets. The number of smaller edges meeting it is already bounded.

On this good event the real and imaginary parts of every sum $\sum_{a\in S}e_Q(\ell a)$ are Lipschitz with constant $C'_k\log Q$ for Hamming distance on the original selections. To compare two good selections, any vertex whose retained status changes either was changed or belongs to an edge occupied in one selection that meets a changed vertex. Charge its at most $k$ vertices to that changed vertex. This comparison only uses the two endpoints. Extend each real-valued function from the good configurations with the same Lipschitz constant $K=C'_k\log Q$ by taking the infimum of its good values plus $K$ times the Hamming distance. Clip the result to $[-Q,Q]$. Its expectation differs from the original by at most $2Q^{-9}$.

In the martingale revealing the independent Bernoulli coordinates of this extension, each increment is bounded by $K$ and its conditional variance by $pK^2$. Indeed the two conditional means for the next coordinate differ by at most $K$. Bernstein's martingale inequality therefore bounds the two-sided tail at $u$ by $2\exp[-u^2/(2QpK^2+2Ku/3)]$. Take $u=C''_k\sqrt{Qp}(\log Q)^{3/2}$ to cover the real and imaginary parts at every frequency, including zero, with positive probability within the good event. Translation invariance makes the original expectation zero at every nonzero frequency. The size estimate and property 2 follow. [Freedman's inequality, Theorem 1.1 in Tropp's exposition](https://tropp.caltech.edu/papers/Tro11-Freedmans-Inequality.pdf)

## Filling the cells

Split an interval maximizer in $[0,P)$ into two parts of length at most $\lceil P/2\rceil$ and translate its larger part into the initial interval of that length. This gives a set $B\subset\mathbb F_P$ of density $\beta\ge\alpha/2$. A modular progression in it would lift to an ordinary one since every adjacent second difference is a multiple of $P$ with absolute value at most $P-1$. Thus $B$ is cyclically $k$-free, and $\beta^{-1}=P^{o_k(1)}$ by the classical lower bound. [Behrend–Rankin lower bound in O'Bryant, Corollary 1](https://arxiv.org/abs/0811.3057)

For each $j\in S$ let $I_j=\{x\in[0,P):\lfloor Qx/P\rfloor=j\}$. On this interval retain the part of an independent uniform affine copy of $B$. Property 1 forces every cyclic progression in the union into one cell, whose retained points all belong to a single copy of $B$. This proves avoidance for every realization.

It suffices below to use $Q\le P^{1/100}$ and $Q$ sufficiently large. Write $D=\lfloor P^{1/4}\rfloor$, $T=\lfloor P^{1/3}\rfloor$, $g=1_B/\beta-1$, and set $u=\epsilon/(Q\log(2P))$. Identify field polynomials of degree at most $D$ up to an additive constant. The set $\mathcal L$ of these classes satisfying
$$
 \left|\mathbb E_x g(x)e_P(F(x))\right|>u
$$
has size $O(\beta^{-1}u^{-2})\le P^{o_k(1)}Q^3$, and excludes constant polynomials. Indeed the unit phase vectors of distinct classes have inner products of modulus at most $D/\sqrt P$ by Weil's bound. For any $h$ of them the absolute row sums of the Gram matrix are at most $1+(h-1)D/\sqrt P$. Consequently $hu^2<\|g\|_2^2(1+(h-1)D/\sqrt P)$ if they all belong to $\mathcal L$. Now $\|g\|_2^2\le\beta^{-1}$ and $\beta^{-1}u^{-2}D/\sqrt P=o(1)$. [Weil's additive character sum estimate, Theorem 3.2](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf)

For a copy with $g_j(x)=g(a_jx+b_j)$, its large classes are obtained from $\mathcal L$ by composing each polynomial with $a_jx+b_j$. A degree-$d$ leading coefficient $c$ becomes $c a_j^d$. With probability $1-o(1)$ both of the following hold for every pair of distinct selected cells.

- No two large nonlinear classes of equal degree in the two cells have the same leading coefficient. For a fixed pair the failure probability is at most $D/(P-1)$, by the root bound for a nonzero polynomial.
- Any two large linear coefficients in the two cells have circular distance greater than $2T$ in $\mathbb F_P$, using least absolute integer representatives. For a fixed pair the failure probability is at most $(4T+1)/(P-1)$ since each slope is uniform and nonzero.

The union bound is $O(m^2|\mathcal L|^2(D+T)/P)=o(1)$ with the parameters above. Also, simultaneously in every selected cell the number of points of its affine copy is at most $2\beta |I_j|$ with probability $1-o(1)$. The mean equals $\beta |I_j|$ and the variance is at most this mean by two-point transitivity and sampling without replacement. Chebyshev's inequality and the union bound cost $O(mQ/(\beta P))=o(1)$. Fix such a realization.

## Local and global phase sums

With the normalized Fourier transform, every grid interval $I$ has $|\widehat{1_I}(\ell)|\le\min(|I|/P,1/(2|\ell|))$ at nonzero signed frequencies. This follows by summing a geometric series and using $|\sin(\pi\ell/P)|\ge2|\ell|/P$. In particular $\sum_\ell|\widehat{1_I}(\ell)|\ll\log(2P)$.

For a fixed polynomial $F$ of degree between two and $D$, at most one selected cell has a large phase class among $\{F+\ell X:\ell\in\mathbb F_P\}$, since the degree and leading coefficient are fixed on this line. On every other cell, expand $1_{I_j}$ in linear characters. Its local mean of $g_j e_P(F)$ then has absolute value at most $(P/|I_j|)u\,O(\log(2P))=O(\epsilon)$.

For a linear or constant test there is at most one cell with a large linear class at distance at most $T$ from its coefficient, by the circular separation. In every other cell the small terms again cost $O(\epsilon)$. Each large term uses an interval coefficient of absolute value at most $1/(2T)$, and $|\mathbb E g_j e_P(F+\ell X)|\le2$. All these other terms combined cost $O(Q|\mathcal L|/T)=O(\epsilon)$. The one exceptional cell in either degree range costs at most three in its local mean, by the cell mass bound. Averaging the cells with normalization $m/Q$ gives an error $O(\epsilon+1/m)=O(\epsilon)$ uniformly for every test. Here $Q|I_j|/P=1+O(Q/P)$.

The remaining term is the phase sum of the unfilled cells, normalized by $m/Q$. For nonlinear $F$, Fourier expansion of each interval and Weil's bound for $F+\ell X$ give absolute value $O(QD\log(2P)/\sqrt P)=O(\epsilon)$. For a nonzero linear test with signed frequency $|\ell|\le P/2$, first consider the continuous union of cells $[j/Q,(j+1)/Q)$ on the circle. Its normalized Fourier coefficient is the normalized coefficient of $S$ at $\ell\bmod Q$ times a unit phase and $\operatorname{sinc}(\pi\ell/Q)$, where $\operatorname{sinc}(t)=\sin(t)/t$. Nonzero multiples of $Q$ give zero. Moving the ends of each selected interval to the first $P$-grid point at or above it changes its normalized coefficient by at most $2Q/P$. The integral over those adjusted cells equals the discrete coefficient times a unit phase and $\operatorname{sinc}(\pi\ell/P)$ of modulus at least $2/\pi$. This proves the required bound using property 2. At frequency zero the normalized cell mass is $1+O(Q/P)$.

In particular the actual density is $(1+O_k(\epsilon))\beta m/Q$. Replacing this provisional normalization by the actual density changes the bounds by a factor $1+O_k(\epsilon)$. Choose $Q$ within constant factors of $(c'_k w)^{k-1}$ using Bertrand's postulate, with $c'_k$ small enough that $\beta m/Q\ge2\alpha/w$. This proves (1).

The tradeoff can also be written in terms of the density $\delta=|A|/P$. Put $L=\log(1/\alpha)$ and take $\log w=\sqrt{L\log P}$. We have $L\to\infty$, $L=o(\log P)$, $\log(1/\delta)=(1+o(1))\log w$ and $|A|=P^{1-o(1)}$. Hence the phase bound in (1) is at most $\delta^{(k-2)/2-o(1)}$. In particular any proposed universal lower bound on these maximum correlations for progression-free sets of size $P^{1-o(1)}$ must allow this rate.

## Verification

Lean checks the error range of each coarse cell along a cyclic progression and the uniqueness of the coarse start and step from two different positions. Run `lake env lean /absolute/path/to/PolynomialPhaseCells.lean` in the event's pinned formal-conjectures checkout. The concentration and large-spectrum bounds are proved above. [Lean declarations](../tools/erdos142/PolynomialPhaseCells.lean)

Run `python3 tools/erdos142/check_phase_cells.py`. It constructs the cell hypergraph from the independent error bounds, fills selected cells with affine copies and exhausts all 96,766 nonconstant cyclic progressions at six triples of parameters with $3\le k\le5$ and $31\le P\le211$. All constructed sets avoid them. The checker also verifies 85,683 polynomial substitutions over $\mathbb F_{13}$ and 3,993 localized character identities over $\mathbb F_{11}$ by exact integer counts. Seed 142 controls the order of the finite greedy constructions and the affine copies. [Independent checker](../tools/erdos142/check_phase_cells.py)
