# Progression-free sets with the expected density on small test sets

Fix $k\ge3$, let $P$ be prime, and write $\alpha=r_k(P)/P$ for the ordinary interval extremal density. Let $\mathcal C$ be any finite family of subsets of $\mathbb F_P$, specified before choosing $A$. Put $\lambda=\log(2w)$, where $w$ is sufficiently large and $w\le P^{1/(200k)}$. There is a cyclically $k$-progression-free set $A\subset\mathbb F_P$ of size at least $r_k(P)/w$ such that, simultaneously for every $C\in\mathcal C$ satisfying

$$
  \frac{|C|}{P}\, w^{k-2}\ \ge\ \lambda^8\log\!\big(2w(1+|\mathcal C|)\big),
                                                               \tag{1}
$$

one has

$$
 \frac{|A\cap C|}{|C|}
    =\big(1+O_k(1/\lambda)\big)\frac{|A|}{P}.                 \tag{2}
$$

For example, at $k=3$ take $w=(\log P)^3$. A set retaining at least $r_3(P)/(\log P)^3$ points has relative density $(1+o(1))|A|/P$ on **every** affine arithmetic progression of length at least $P/(\log P)^{1.9}$, including progressions that wrap on the cycle. There are at most $P^3$ such tests. The results below also cover translated Bohr sets, the neighborhoods of frequencies used for density increments in upper bounds for $r_3$. [Raghavan's density increment, Proposition 4.2](https://arxiv.org/html/2603.27045v3#S4)

## Independent choices before deleting conflicts

Use the circle cell hypergraph of the companion proof. Its size-$k$ edges have maximum degree $O_k(Q)$ and pair degree $O_k(1)$. All its edges of sizes $2,\ldots,k-1$ together have maximum degree $O_k(1)$. Avoiding every edge ensures that any cyclic progression through the selected cells stays in one cell. Choose a prime $Q\asymp w^{k-1}/\lambda^4$, put $t=4/w$, $M=Qt\asymp w^{k-2}/\lambda^4$, and $n=\lceil P/Q\rceil$. For large parameters $Q\le P^{1/100}$. The cells $I_j=\{x:\lfloor Qx/P\rfloor=j\}$ have size at most $n$. [Cell construction and its proof](prime-polynomial-bias.md#choosing-the-cells)

As in the companion proof, take a cyclically $k$-free $B\subset\mathbb F_P$ of density $\alpha/2\le\beta\le\alpha$ from one half of an interval maximizer. Independently on each cell draw a Bernoulli selector $Y_j$ of mean $t$ and a uniform affine copy $B_j$ of $B$. Temporarily keep $I_j\cap B_j$ if $Y_j=1$ and its size $Z_j=|I_j\cap B_j|$ is at most $2\beta n$. Then delete every selected cell which belongs to a hyperedge all of whose selectors equal one. This gives a cyclically $k$-free set $A$ in every outcome.

For each fixed test $C$ with $\mu=|C|/P>0$, define

$$
 W_j=\frac{Y_j1_{\{Z_j\le2\beta n\}}|I_j\cap B_j\cap C|}{2\beta n},
 \qquad s_C=\frac{t|C|}{2n}\asymp M\mu .
$$

The $W_j$ are independent, lie in $[0,1]$, and have total mean between $s_C-O(M/(\beta n))$ and $s_C$. Indeed $\mathbb E Z_j=\beta|I_j|$ and $\operatorname{Var}Z_j\le\beta|I_j|$ by the pair inclusion probabilities of an affine copy. On $Z_j>2\beta n$, one has $Z_j\le2(Z_j-\mathbb EZ_j)^2/(\beta n)$, so the loss in expected unnormalized cell mass is at most two. The relative error in $s_C$ is $O(1/(\beta n\mu))=o(1/\lambda)$ for all tests in (1). Here $\beta^{-1}=P^{o_k(1)}$ and (1) implies $\mu\ge P^{-1/200}$. Bernstein's inequality gives

$$
 \Pr\big(\big|\textstyle\sum_j W_j-s_C\big|>2s_C/\lambda\big)
    \le 2\exp(-c s_C/\lambda^2)
$$

for large $P,w$. The same estimates apply to $C=\mathbb F_P$ regardless of the family size.

## What the deletions cost on each test

With probability at least $1-Q^{-10}$, the occupied edges have maximum vertex degree at most $C_k\log Q$. This is one event for the entire family. For a fixed vertex, the links of its size-$k$ edges split into $O_k(1)$ matchings by the pair-degree bound. Each matching contains an expected $O_k(Qt^{k-1})=O_k(1)$ occupied links, with independent indicators. A binomial tail and the union bound over vertices prove the assertion, since the smaller edges have bounded degree. On the event, the occupied edges split into $K\le C'_k\lambda$ matchings by greedy coloring.

For every edge $e$ put

$$
 V_e=\frac1k\left(\prod_{i\in e}Y_i\right)\sum_{j\in e} W_j .
$$

These variables lie in $[0,1]$. Variables on disjoint edges are independent, including their affine choices. For $j\in e$ the expected contribution of $W_j$ times the selector product is $t^{|e|-1}\mathbb E W_j$. The degree bounds give

$$
 \sum_e\mathbb E V_e
     \ll_k (Qt^{k-1}+t)\sum_j\mathbb E W_j
     \ll_k s_C/\lambda^4.                                      \tag{3}
$$

Write $Z=\max_{\mathcal M}\sum_{e\in\mathcal M}V_e$ over all matchings. The following inequality needs independence only on disjoint edges:

$$
 \mathbb Ee^Z
 \le\sum_{\mathcal M}\mathbb E\prod_{e\in\mathcal M}(e^{V_e}-1)
 \le\prod_e\big(1+(e^1-1)\mathbb EV_e\big)
 \le\exp\big((e^1-1)\sum_e\mathbb E V_e\big).                 \tag{4}
$$

For the first inequality expand the exponential of a maximum-weight matching as a product. Each subset in its expansion is a matching and every summand is nonnegative. For the second, factor on each matching and use $e^x-1\le(e^1-1)x$ on $[0,1]$. This avoids counting large numbers of overlapping occupied edges as independent events.

Let $D_C$ be the lost mass in units of $2\beta n$. Each deleted vertex with $W_j>0$ lies in an occupied edge and has been counted at least once in $k\sum_eV_e$. On the common degree event, $D_C\le kKZ$. Markov's inequality with (3) and (4) shows

$$
 \Pr\{D_C>s_C/\lambda\text{ and the degree event holds}\}
    \le\exp(-c_k s_C/\lambda^2).
$$

For a test in (1), $s_C/\lambda^2\gg_k\lambda^2\log(2w(1+|\mathcal C|))$. Both failure probabilities sum to $o(1)$ over the qualifying tests. Include the full group separately, using $s_{\mathbb F_P}\asymp M$ and $M/\lambda^2\to\infty$. Thus in some outcome $|A\cap C|=(1+O_k(1/\lambda))\beta t|C|$ simultaneously. The full-group estimate gives $|A|\ge r_k(P)/w$ and (2).

## Consequence for arithmetic progressions and Bohr sets

There are cyclically $k$-free sets of size $P^{1-o(1)}$ and density $\delta\to0$ with the following property. For every fixed $\eta>0$, **every** arithmetic progression and every translated Bohr set of rank at most $(\log P)^{10}$ and ambient density at least $\delta^{k-2-\eta}$ have relative density $(1+o(1))\delta$ in the sense of (2). The same sequence of sets works for every $\eta$. The assertion is substantive when $0<\eta<k-2$.

Indeed take $L=\log(1/\alpha)$ and $\log w=\sqrt{L\log P}$. Then $\log(1/\delta)=\log w+L+O(1)=(1+o(1))\log w$ and $\log\log P=o(\log w)$. A Bohr set of rank $r$ is defined by frequencies $\gamma_1,\ldots,\gamma_r$ and radii $0<\rho_i\le1/2$ through $\|\gamma_i x/P\|\le\rho_i$. Each radius has only $O(P)$ distinguishable choices, even if allowed to vary by coordinate. There are at most $P^{O(1+r)}$ translated sets of rank at most $r$. For the preceding rank range the logarithm of this family size is $O((\log P)^{11})$. Condition (1) now holds uniformly for the displayed densities. The rank cutoff can more generally be any $r$ with $\log(2+r\log P)=o(\log w)$.

In particular, a fixed positive relative density increment on any translated Bohr set requires

$$
 \sum_{i=1}^r \log\lceil1/\rho_i\rceil
       \ge (k-2-o(1))\log(1/\delta)
$$

along these examples. To see the volume estimate, partition the product of circles into $\prod_i\lceil1/\rho_i\rceil$ equal boxes. Two independent uniform images of field elements land in the same box with probability at least its reciprocal, by Cauchy–Schwarz. Their difference then belongs to the original Bohr set. Translation leaves its ambient density fixed. A possible violation of the displayed cost bound already has $r=O_k(\log(1/\delta))$ since every $\lceil1/\rho_i\rceil\ge2$. This places it within the rank range just proved. Determining what increments are forced on an arbitrary near-maximal set remains a step toward the asymptotic problem.

## Verification

Run `lake env lean /absolute/path/to/MatchingPartition.lean` in the event's pinned formal-conjectures checkout. The two Lean theorems verify the deterministic product expansions used on the two sides of (4). The probability and density estimates are proved above. [Lean file](../tools/erdos142/MatchingPartition.lean)

Run `python3 tools/erdos142/check_matching_partition.py` from the research checkout. The checker enumerates all 8,748 weighted selector outcomes across six finite hypergraph examples. It checks deletion accounting and the factorization of the matching polynomial using exact probabilities. It also checks 16,365 Bohr-volume examples of ranks one through three in cyclic groups of orders 17, 31 and 47. All checks are deterministic. [Python file](../tools/erdos142/check_matching_partition.py)
