# Uniform progression-free sets on the whole prime cycle

Fix $s\ge2$ and $k\ge2^{s-1}+1$, put $d=\lceil\log_2 k\rceil$, and let $L=\log(P/r_k(P))$ for a prime $P$. For every sufficiently large prime $P$ there is a set $A\subset\mathbb Z/P$ containing no nonconstant **cyclic** $k$-term progression, with

$$
 |A|\ge r_k(P)\exp[-O_{s,k}(L^{1/d})],\qquad
 \|\mu_A-1\|_{U^s(\mathbb Z/P)}=o(1).
$$

Here $r_k(P)$ is the ordinary interval extremum, $\mu_A=1_A/(|A|/P)$, and norms use uniform probability. In particular at three terms this gives genuine modular progression avoidance and fourth Fourier mass tending to zero on every large prime cycle with the same leading log-density loss as the interval extremum. At five terms the uniformity is $U^3$, and at nine terms it is $U^4$. This leaves the size of the unrestricted extremum undetermined.

Bennett and Bohman give sparse uniform sets at $k_0=2^{s-1}+1$. The team's affine-fiber construction gives near-extremal $U^2$ uniformity on composite cycles and relative to an integer interval. We use their construction as a starting point. The higher cube calculation and the conversion to a whole prime cycle are proved below. Shao asks separately about three-term avoidance and $U^s$ uniformity for $s>2$ on prime cycles. Our unconditional threshold at those uniformity levels is $k\ge2^{s-1}+1$. [Bennett and Bohman, Corollary 2.1](https://arxiv.org/pdf/1308.3732#page=6) · [Team theorem and affine-fiber argument](https://github.com/zeemy23/open-math-agents/blob/697a20760b98eba8a0b0e065fdee8d69412e7034/research/erdos142/uniform-sets/IntervalUniformity.md) · [Shao, §4](https://arxiv.org/html/2611.29676v1#S4)

## What repeated rows cost on a cube

Write $t=2^s$ and $V=\{0,1\}^s$. For $\Omega\subset V$ put $M_\Omega(f)=\mathbb E_{x,h}\prod_{\omega\in\Omega}f(x+\omega\cdot h)$. All indicators here are real. The alternating sum of these moments is $\|f-1\|_{U^s}^t$. The Gowers–Cauchy–Schwarz inequality, applied after expanding $f=1+(f-1)$, gives $M_\Omega(f)=1+o(1)$ whenever $\|f-1\|_{U^s}=o(1)$.

Let $E\subset H$ have density $\theta$ in an abelian group of size $Q$, with $\|\mu_E\|_{U^s}\le2$. Let $B\subset\mathbb F_R$ have density $\beta$, where $R$ is prime. On each $x\in E$ put an independent uniform affine image $a_xB+b_x$ with $a_x\ne0$. Call the set of row-value pairs $D$. It has density $\theta\beta$. If $E$ and $B$ avoid $k$-term progressions with nonzero step, so does $D$, by projecting first to the row and then within a single row. We claim

$$
\left|\mathbb E_{\rm affine}\|\mu_D-1\|_{U^s}^t-\|\mu_E-1\|_{U^s}^t\right|
\ll_s \beta^{-t}(R^{-1}+Q^{-2/t}). \tag{1}
$$

For a fixed $\Omega$, condition on the outer cube. If each row occurs at most twice among its specified vertices and the inner cube labels are distinct, a single row hit has its prescribed probability $\beta$. A pair of distinct hits has probability $|B|(|B|-1)/(R(R-1))$, differing from $\beta^2$ by a relative $O(1/|B|)$. The exceptional inner cubes with two coincident labels have proportion $O_s(1/R)$, since some direction coefficient in their difference is a unit. Their inner product after normalization is bounded by $\beta^{-t}$. The outer weight has mean $M_\Omega(\mu_E)\le2^t$ by Gowers–Cauchy–Schwarz.

If three specified vertices have the same outer row, two independent equations in the outer directions hold. They have probability exactly $Q^{-2}$ for any fixed three distinct vertices. Reflect the Boolean coordinates to send the first vertex to zero. The other two are distinct nonzero zero-one vectors; two of their coordinates give a minor of determinant $\pm1$. The original base point of the cube is still uniform independently of its directions. Requiring even one specified row to belong to $E$ therefore bounds the total weight of such outer cubes by $O_s(Q^{-2}\theta^{1-t})$. The zero-direction term in the recursive norm identity gives

$$
 2^t\ge\|\mu_E\|_{U^s}^t
 \ge Q^{-1}\|\mu_E^2\|_{U^{s-1}}^{t/2}
 \ge Q^{-1}\theta^{-t/2}.
$$

Thus $Q^{-2}\theta^{1-t}\ll_s Q^{-2/t}$. Bounding the inner factor on these cubes by $\beta^{-t}$ proves (1) after summing over $\Omega$. The empty subset has zero comparison error.

## Dense auxiliary cycles of controlled size

For each large real $T$, we can choose a squarefree modulus $M\asymp_{s,k}T$ and a cyclically $k$-free $E\subset\mathbb Z/M$ satisfying

$$
 \log(1/\theta)=O_{s,k}((\log T)^{1/d}),\qquad
 \|\mu_E-1\|_{U^s}=o(1). \tag{2}
$$

A fixed number of such moduli may be chosen pairwise coprime. Choose a prime $Q$ within a constant factor of $\exp(C(\log T)^{1/d})$ and a different prime $R\asymp T/Q$. Bennett–Bohman's Corollary 2.1 supplies a $k_0$-free and hence $k$-free uniform outer set on $\mathbb Z/Q$. The displayed zero-direction bound gives its log-density loss $O_s(\log Q)$. In $\mathbb Z/R$ use a $k$-free subset of $[0,\lfloor R/3\rfloor)$ of density $\beta\ge\exp[-C_k(\log T)^{1/d}]$. This follows from the Rankin–O'Bryant lower bound. Its modular progressions would lift to ordinary ones by the bound on adjacent second differences. Choose $C$ large enough in terms of $s,k$. Both errors in (1) tend to zero, so some realization in the cyclic product gives (2). Applying Bertrand's postulate to finitely many successive dyadic intervals permits exclusion of all previously chosen prime factors at bounded multiplicative cost. All these factors tend to infinity. [Rankin–O'Bryant bound](https://arxiv.org/abs/0811.3057)

## Making a surviving prime-cycle step short

Fix $J=2k$, $b=\operatorname{lcm}(1,\ldots,J)$ and an integer $q>4b$. We first keep $q$ fixed and will then let it grow. Write $[z]_P\in[0,P)$ for the integer representative. For each $1\le j\le J$ use the two integer labels

$$
 z_i(x)=[jqx+\tau]_P,\qquad \tau=0,\ \lfloor P/2\rfloor.
$$

There are $2J$ such labels. The final label is $z_0(x)=[bx]_P$. Independently for each label choose one auxiliary modulus $M_i$ as in (2), with $T=\exp((2t+2)L)$, the moduli pairwise coprime. Use the corresponding $E_i$ and write $r_i(x)=z_i(x)\bmod M_i$. Require $r_i(x)\in E_i$ for every label. For every auxiliary label $i\ne0$ give each retained row an independent uniform tag in $\mathbb Z/q$ and require $z_i(x)$ to have that tag modulo $q$.

Let a nonconstant prime-cycle progression of step $h$ pass these tests. Pigeonholing $0,qh/P,\ldots,Jqh/P$ modulo one gives $j\le J$ with signed representative $e=jqh-Pm$ of size at most $P/J$. Its $k$ successive positions span an arc of length at most $(k-1)P/J<P/2$. For sufficiently large $P$ at least one of the two cuts specified by $\tau$ leaves all these points in an ordinary progression of step $e$. Reduction modulo $M_i$ forces their rows equal because $E_i$ is $k$-free. The common tag now forces $q\mid e$, and hence $q\mid m$ since $P$ is coprime to $q$. Therefore

$$
 bh-P(b/j)(m/q)=(b/j)(e/q),\qquad |(b/j)(e/q)|\le bP/q.
$$

In the final label the signed step is nonzero and has size at most $bP/q$. Discard all $x$ with $z_0(x)<\lceil bP/q\rceil$. A progression still present in the final label cannot cross this gap, so it lifts to an ordinary nonconstant progression. Its rows modulo $M_0$ must again be equal.

Put $n=\lceil P/M_0\rceil$ and take a prime $2n<R<4n$. Partition an interval extremizer in $[0,P)$ into intervals of length at most $n$. Translating a most populated part gives a cyclically $k$-free $B\subset\mathbb Z/R$ of density $\beta\ge e^{-L}/8$. For each retained final row, take an independent random translate of $B$. Require the integer quotient $\lfloor z_0(x)/M_0\rfloor$ to belong to that translate modulo $R$. An ordinary progression with constant final row would give a nonconstant progression inside the translate, since the quotient lies in $[0,n)$. This proves that the resulting $A$ is cyclically $k$-free for every realization.

## Uniformity on the whole prime cycle

Set $\Delta=q^{-2J}\beta\prod_i\theta_i$ and let $G$ denote the discarded gap in the final label. Partition its complement in the ordinary interval $[0,P)$ into $O_{k,q}(1)$ intervals $I$, each of length less than $P/2$, on which **every** label $z_i$ is an affine integer function. Cutting at their wrap points and at the preimages of the ends of the gap suffices. The subintervals and all outer sets are deterministic. For each $I$ we show

$$
 \mathbb E_{\rm tags,translates}
 \left\|1_I(1_A/\Delta-1)\right\|_{U^s(\mathbb Z/P)}^t=o_{k,s,q}(1). \tag{3}
$$

Expand the centered product on cubes all of whose vertices belong to $I$. Such cubes lift uniquely to ordinary integer cubes: every face congruence is an equality because its four labels lie in an interval shorter than $P/2$, and the base point and adjacent vertices determine the lifted directions. The parameters $(x,h_1,\ldots,h_s)$ then lie in $[-P,P]^{s+1}$.

Suppose in a fixed cube that all its vertices have distinct rows for each given label. Independence of the tags and final row translations shows that for every subset $\Omega$ the conditional expectation of its normalized product is exactly the product of just the outer weights $\mu_{E_i}(r_i)$ at its specified vertices. The proportion of exceptional integer parameters, normalized by $P^{s+1}$, is $O_{s,k}(\sum_i(1/M_i+1/P))$. In fact the slope of each label on $I$ is invertible modulo its modulus for large $P$. Equality of two rows imposes one congruence on a direction with coefficient $\pm1$ after removing that slope. The raw normalized product and the outer product are each bounded by $\Delta^{-t}$. For fixed $q$ this is at most $\exp(tL+O_{s,k,q}(L^{1/d}+1))$, while every $M_i\gg_{s,k}T$. The total error tends to zero.

For the remaining outer products put $M=\prod_i M_i=\exp(O_{s,k}(L))$. The lower bound for $r_k(P)$ gives $L=O_k((\log P)^{1/d})$, so $M=P^{o(1)}$. By the Chinese remainder theorem the product of outer weights is a periodic function of a single integer variable with period $M$, equal under the product identification to one affine change of each $\mu_{E_i}$. Its $\Omega$-cube moment over $\mathbb Z/M$ factors into the separate moments $M_\Omega(\mu_{E_i})=1+o(1)$.

To apply this on $I$, partition the integer parameter region into boxes of side $M$. Complete boxes give the exact periodic average. The conditions $x+\omega\cdot h\in I$ have $O_s(1)$ boundary hyperplanes in $[-P,P]^{s+1}$. Boxes meeting them contain $O_s(MP^s)$ parameters: each lies in a strip of thickness $O_s(M)$ about one such hyperplane. Thus the normalized sum differs from the unrestricted periodic average times the normalized size of the parameter region by $O_s((M/P)\Delta^{-t})=o(1)$. The main factor from the region is common to every $\Omega$. The alternating sum cancels, proving (3).

Choose a realization with the sum of these finitely many $t$th powers tending to zero. The triangle inequality bounds the full balanced norm by the sum of the norms on the pieces plus $\|1_G\|_{U^s}$. For the latter, keeping only the base and its $s$ neighboring cube vertices bounds $\|1_G\|_{U^s}^t\le(|G|/P)^{s+1}$, as these vertices are independent. The bijection $x\mapsto bx$ gives $|G|/P\le b/q+1/P$. For each fixed $q$ the resulting upper limit is at most $(b/q)^{(s+1)/t}$.

Now let $q$ tend to infinity sufficiently slowly by a diagonal choice, also imposing $\log q\le L^{1/d}$ and that the prime factors of all $M_i$ exceed $Jq+b$. These conditions hold eventually at each fixed $q$. The mean is bounded by the Gowers norm, so the actual density is $(1+o(1))\Delta$ and replacing $\Delta$ by this density preserves balanced uniformity. The $2J$ tags cost $2J\log q=O_k(L^{1/d})$, the fixed number of outer factors costs $O_{s,k}(L^{1/d})$, and the single inner set costs at most $L+\log 8$. This proves the claimed size.

## Verification

Lean checks that a common tag yields the claimed final step, that two opposite cuts cover a short arc, and that each step outside the final gap lifts to an ordinary integer step. The probabilistic and asymptotic arguments are the written proof above. To replay the three algebraic lemmas, run `lake env lean /absolute/path/to/PrimeCycleCharts.lean` in the event's pinned formal-conjectures checkout. [Lean file](../tools/erdos142/PrimeCycleCharts.lean)

Run `python3 tools/erdos142/check_prime_charts.py` from the research repository root. It exhausts all 276,726 nonzero differences at the seven specified pairs of lengths and primes, from $(3,23)$ through $(5,200003)$. It checks 556,906 starting positions, using the integer wrap and gap boundary events to cover all starts on the larger cycles. The divisibility tests leave 54 candidate differences and each obeys the final lift. [Exact chart checker](../tools/erdos142/check_prime_charts.py)

Run `python3 tools/erdos142/check_uniform_cubes.py` from the same directory. It checks all 47,244 Boolean triple minors in dimensions two through six, and 1,232 exact collision counts on cycles of orders 3, 5, 6 and 9. On the 15-cycle it evaluates 100 affine-row realizations both directly and by conditioning on their rows, across all 3,375 two-cubes and 50,625 three-cubes. Both comparisons agree as integers. The checks use standard Python and deterministic exhaustive ranges. [Exact cube checker](../tools/erdos142/check_uniform_cubes.py)
