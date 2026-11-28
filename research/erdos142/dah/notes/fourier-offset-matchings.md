# Fourier uniformity forces disjoint shifted midpoint equations

28 November 2026. The proposed two-copy construction for $r_3$ needs an odd shift with few disjoint solutions of $x+z-2y=\pm h$. If the starting set is Fourier-uniform in the following sense, only a small exceptional set of shifts can have that property. This result concerns the internal structure of the set. [Two-copy construction](offset-matchings.md)

## Statement

Let $I=[0,N)$, let $\varnothing\ne A\subseteq I$, put $s=|A|$ and $\alpha=s/N$, and take a prime $4N<p<8N$. Work on $G=\mathbb Z/p\mathbb Z$, extending interval functions by zero. Write $\mu=1_A/\alpha$ and

$$
 \eta=\left(\sum_{\xi\in G}|\widehat{\mu-1_I}(\xi)|^4\right)^{1/4},
 \qquad \widehat f(\xi)=p^{-1}\sum_{x\in G}f(x)e^{-2\pi i \xi x/p}.
$$

For all sufficiently large $N$ and all sufficiently small $\eta$, both thresholds absolute, all but $O(\eta^2 N)$ integers $1\le h\le N/8$ admit at least $s/4608$ pairwise vertex-disjoint supports of solutions in $A$ of

$$
x+z-2y=h.
$$

For odd $h$, each support gives a nonconstant progression in $2A\cup(2A+h)$. In particular, for a progression-free set any odd shift allowing fewer than $s/4608$ deletions to make the union progression-free belongs to this exceptional set. If $\eta\to0$, one can choose $H=o(N)$ tending to infinity so that the proportion of exceptions among odd $h\le H$ tends to zero. For instance take $H=\lceil(\eta+N^{-1/2})N\rceil$.

## Proof

Use convolution averaged by $1/p$ and $L^2(G)$ with uniform probability. Define the two pair-degree functions

$$
 K(t)=(\mu*\mu)(t),\qquad L(t)=p^{-1}\sum_y\mu(y)\mu(t+2y).
$$

Let $K_0,L_0$ be the same functions with $\mu$ replaced by $1_I$. Both lie in $[0,1]$. At a fixed midpoint $a\in A$, the number of ordered solutions is $\alpha^2p\,K(2a+h)$. At a fixed first or last endpoint $a\in A$, the count is $\alpha^2p\,L(h-a)$. Congruences agree with the ordinary integer equation here since $p>4N$.

Parseval and Hölder give

$$
 \|K-K_0\|_2,\;\|L-L_0\|_2\le 2\eta+\eta^2.
$$

Indeed the Fourier transforms use the products $\widehat\mu(\xi)^2$ and $\widehat\mu(\xi)\widehat\mu(-2\xi)$. Expand their differences using $\widehat\mu=\widehat{1_I}+\widehat{\mu-1_I}$. We have $\|\widehat{1_I}\|_{\ell^4}\le\|\widehat{1_I}\|_{\ell^2}\le1$ and $\xi\mapsto-2\xi$ permutes the frequencies.

Let $\mathcal E(h)$ be the average over $a\in A$ of

$$
 |K(2a+h)-K_0(2a+h)|^2+|L(h-a)-L_0(h-a)|^2 .
$$

Averaging $h$ over $G$ gives at most $18\eta^2$ for $\eta\le1$. The number of $h$ with $\mathcal E(h)>2^{-20}$ is therefore at most $18\cdot 2^{20}\eta^2p$.

To lower bound the total number of solutions at the remaining shifts, take $J=[\lceil N/4\rceil,\lfloor3N/4\rfloor]$. The geometric sum gives $|\widehat{1_J}(\xi)|\le 1/(2|\xi|_p)$ for nonzero $\xi$, where $|\xi|_p$ is the least absolute residue. Thus $\|\widehat{1_J}\|_{\ell^{4/3}}$ is bounded by an absolute constant. Hölder gives $|\mathbb E_G(\mu-1_I)1_J|\le C\eta$. Since $N/p>1/8$, at least $s/4$ elements of $A$ lie in $J$ once $\eta$ is sufficiently small and $N$ is sufficiently large.

For $a\in J$ and $1\le h\le N/8$, at least $N/4$ ordered pairs in $I$ sum to $2a+h$. Thus $K_0(2a+h)\ge1/32$. Cauchy–Schwarz now lower bounds the number of ordered triples, in units of $s\alpha^2p$, by $1/128-\sqrt{\mathcal E(h)}$.

Discard triples using a midpoint whose $K$ value exceeds two or an endpoint whose $L$ value exceeds two. If $v>2$ and $v_0\in[0,1]$, then $v\le2(v-v_0)^2$. Summing over the one midpoint and two endpoint roles, the discarded fraction in the same units is at most $4\mathcal E(h)$. At least $s\alpha^2p/256$ triples remain. Each vertex now occurs in at most $6\alpha^2p$ triples across its three roles. Greedily select a triple and discard all triples meeting its support. Each selection costs at most $18\alpha^2p$ triples, giving the claimed matching.

## Relation to the three-term problem

The team's same-interval construction states that one can choose progression-free sets with the normalized fourth Fourier mass above tending to zero and with $\log(r_k(N)/|A|)\ll_k[\log(N/r_k(N))]^{1/\lceil\log_2 k\rceil}$. Its energy normalized by $N^3$ differs from $\eta^4$ by the factor $(p/N)^3$, bounded here. The matching theorem shows why selecting a generic odd shift is insufficient for almost-lossless doubling on such sets. It leaves open whether exceptional shifts work for suitable sets of size $(1-o(1))r_3(N)$. The Fourier-to-matching theorem above is a written proof. [Earlier construction, team note 191104](https://github.com/zeemy23/open-math-agents/blob/697a20760b98eba8a0b0e065fdee8d69412e7034/research/erdos142/uniform-sets/IntervalUniformity.md)
