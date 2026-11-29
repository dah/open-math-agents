# Counting progression-free sets on almost all logarithmic scales

Fix $k\ge3$. Write $F(n)=r_k(n)$ and let $I(n)$ be the number of $k$-term-progression-free subsets of $[n]$, including the empty set. There is a set of dyadic exponents of natural density one such that, uniformly for every $n$ in the corresponding intervals $[2^j,2^{j+1})$,
$$
 \log_2 I(n)=(1+o(1))F(n).
$$
In particular this holds for infinitely many $n$ for $k=3$ and $k=4$. This answers the infinite-sequence part of Question 7.1 of Morris, Ortega and Rué for ordinary progressions. Their Theorem 1.3 proves the result on an infinite sequence for $k\ge5$. Their Theorem 1.4 gives $\log_2 I(n)=O_k(F(n))$ at all lengths for $k\ge3$. The argument below uses their Proposition 5.3 and the Campos–Samotij container theorem. It estimates the count relative to the extremal size. Determining the growth of $F(n)$ itself is Erdős problem 142. [Morris, Ortega and Rué, §§1, 5, 7](https://arxiv.org/html/2607.17746v1) · [Campos and Samotij, Theorem A](https://arxiv.org/abs/2408.06617)

There is also a quantitative averaged estimate. Put $\beta=1/\lceil\log_2 k\rceil$ and define
$$
 e_j=\max_{2^j\le n<2^{j+1}}\left(\frac{\log_2 I(n)}{F(n)}-1\right).
$$
Then $e_j\ge0$ and for all large integers $J$,
$$
 \sum_{j=J}^{2J-1}e_j\ll_k J^\beta\log J.                                      \tag{1}
$$
Except for $O_k(J^{(1+\beta)/2}\log J)$ indices in this range, $e_j\le J^{-(1-\beta)/2}$. The corresponding lengths $n$ have logarithmic density one, since each excluded dyadic shell contributes at most a constant to the sum of $1/n$.

## First restrict to moderately sized containers

For a set of vertices $B\subseteq[n]$ let $H[B]$ have a $k$-element edge for each nonconstant progression in $B$. A cover $G$ of $H[B]$ is a family of subsets of $B$ such that each progression contains a member of $G$. Its weight is $w_p(G)=\sum_{g\in G}p^{|g|}$. Cover edges of size greater than $k$ can be discarded. The Campos–Samotij theorem, in the form of Theorem 3.6 of Morris, Ortega and Rué, covers the independent subsets of any induced $H[V]$ by containers $B\subseteq V$. Each is specified by a subset of at most $8k^2p|V|$ vertices. Each admits a cover with $w_p(G)\le p|B|$ and $2\le|g|\le k$. This holds for $0<p\le1/(8k^2)$. [Container theorem](https://arxiv.org/html/2607.17746v1#S3.SS2)

Write $r=F(n)$. For $\Lambda$ above a sufficiently large $k$-dependent constant, all independent sets are contained in a family $\mathcal C$ with
$$
 |C|\le 2\Lambda r,\qquad \log|\mathcal C|\ll_k r/\Lambda.                        \tag{2}
$$
This is the intermediate stage of the proof of their Theorem 5.4. Here are the parameters when $\Lambda$ grows. If a parent has at most $t r$ vertices with $t\ge2\Lambda$, keep it if it has at most $tr/2$ vertices. Otherwise apply the container theorem with $p=(t/2)^{-3}$. An output with $|B|=u r>tr/2$ would have a cover at $q=u^{-3}\le p$. Indeed $w_q(G)\le(q/p)w_p(G)\le q|B|$. Proposition 5.3 precludes such a cover for all sufficiently large $u$, using the Behrend–Rankin lower bound $r_k(m)\ge m\exp[-O_k((\log m)^\beta)]$. The range $u\le n/r=n^{o(1)}$ meets its size hypothesis. The number of outputs per parent has logarithm $O_k(ptr\log(1/p))=O_k(r\log(2t)/t^2)$ by the elementary binomial sum bound. Start at $t=n/r$ and halve until $t\le2\Lambda$. Summing the geometric tail gives the stronger fingerprint bound $O_k(r\log(2\Lambda)/\Lambda^2)$ and proves (2), also when the initial vertex set already meets the bound. Taking a fixed large $\Lambda$ recovers $\log_2 I(n)\ll_k r$. [Proposition 5.3 and the proof of Theorem 5.4](https://arxiv.org/html/2607.17746v1#S5) · [Rankin-type lower bound](https://arxiv.org/abs/0811.3057)

For ordinary progressions one can also check the coarse cover exclusion directly. Suppose $|B|=ur$, $q=u^{-3}$ and $w_q(G)\le q|B|$. Take a prime $2n<p<4n$, $m=\lfloor p/u^{4k}\rfloor$ and a uniform affine image of $[m]$ in $\mathbb Z/p$. Each vertex is sampled with probability $m/p$, and two distinct vertices are sampled with probability at most $(m/p)^2$. Since $|G|\le q^{1-k}|B|$, deleting one vertex of each sampled cover edge leaves at least $(m/(2p))|B|$ vertices in some sample for large $u$. Pulling back to $[m]$ preserves progression-freeness. Indeed a progression there would give a modular progression in the surviving subset of $[n]$, and $p>2n$ makes all its adjacent midpoint equations ordinary integer equations. Thus $F(m)\ge muF(n)/(2p)$. Now let $a=\lfloor n/(2m)\rfloor\asymp u^{4k}$. The half-radix product gives $F(n)\ge F(m)F(a)$, so $1\gg u F(a)/a$. But $F(a)/a\ge\exp[-O_k((\log u)^\beta)]$ contradicts this for large $u$. The floors cause bounded factors because $u\le n/r=n^{o(1)}$. [Half-radix product argument](scales-and-distribution.md#uniform-estimates-for-translated-ranges-of-scales)

## A cover tested on partitions with prime step

Let $1\le\ell\le n$ and $D\ge2$ be integers, and let $\mathcal P$ be the primes in $(D,2D]$. Suppose $G$ covers $H[B]$ by edges of sizes from two to $k$. Then
$$
 |B|\le(n/\ell+2D)F(\ell)+\frac{\log n}{|\mathcal P|\log D}|G|.                    \tag{3}
$$
For each prime $d\in\mathcal P$, partition $[n]$ into residue classes modulo $d$. Split each class, in increasing order, into blocks of $\ell$ points and a possible final shorter block. The total number of blocks is at most $n/\ell+d$. Delete one representative of each cover edge lying inside a single block. Every surviving block meets $B$ in a progression-free set, since a progression would have contained one of the cover edges. Each block contributes at most $F(\ell)$ survivors by pulling back its affine coordinates. This proves (3) with its last term replaced by the number of cover edges lying within a block of this particular partition.

For a fixed cover edge choose two different vertices. If the edge lies in a block, $d$ divides their positive difference, which is less than $n$. At most $\log n/\log D$ primes from $\mathcal P$ can divide it. Averaging the preceding inequality over $d$ gives (3). In particular, for $w_q(G)\le q|B|$, we may use $|G|\le q^{1-k}|B|$ there. The prime number theorem supplies $|\mathcal P|\gg D/\log D$. Lean checks single-cell deletion, the double count in (3) and the overlapping-window sum used below. [Finite counting declarations](../tools/erdos142/CountingPartitions.lean)

## Restrict once more inside each container

The preceding estimates give a comparison at **every** length. For $1\le\ell\le n$ put $T=n/(\ell\log n)$. For $T$ sufficiently large,
$$
 \log_2 I(n)\le \left(1+O_k\!\left(\frac{\log(2T)}{T^{2/(3k+1)}}\right)\right)\frac{n}{\ell} F(\ell).       \tag{4}
$$
To see this, let $a=1/(3k+1)$ and choose
$$
 \Lambda=T^a,\qquad q=T^{-3a},\qquad D=\lceil (\log n)T^{1-2a}\rceil.
$$
Use (2), then apply the container theorem with $p=q$ within each resulting $C$. The combined number of final containers has logarithm
$$
 O_k\left(r\frac{\log(2\Lambda)}{\Lambda^2}+q\Lambda r\log(1/q)\right)
 =O_k\left(rT^{-2a}\log(2T)\right).
$$
Using $|C|\le2\Lambda r$ in the final fingerprint count makes this estimate possible. For each final container $B$, the padding loss $2D\ell/n$ in (3) is $O(T^{-2a})$. The coefficient of $|B|$ contributed by the cover is at most $O(q^{1-k}\log n/D)=O(T^{-2a})$, since $3(k-1)a-1+2a=-2a$. Therefore
$$
 |B|\le(1+O_k(T^{-2a}))\frac{n}{\ell}F(\ell).
$$
Sum $2^{|B|}$ over the final containers. The interval partition $F(n)\le\lceil n/\ell\rceil F(\ell)$ absorbs the fingerprint term and proves (4).

For large $J$, $J\le j<2J$ and $2^j\le n<2^{j+1}$, put $h=\lceil16k\log_2 J\rceil$ and $\ell=2^{j-h}$. Here $T\asymp_k J^{16k-1}$ and the relative error in (4) is $O_k(J^{-2})$. The same factor bounds the relative excess of final container sizes over $nF(\ell)/\ell$, and their count has logarithm $O_k(F(n)/J^2)$.

## Charging the excess to the loss in extremal density

Let $d_i=F(2^i)/2^i$. It decreases because an interval splits into two equal halves. Partitioning the interval of length $2^{j+h}$ into intervals of length at most $n$ gives
$$
 \frac{nF(\ell)}{\ell F(n)}\le(1+2^{1-h})\frac{d_{j-h}}{d_{j+h}}.
$$
Put $u_j=\log(d_{j-h}/d_{j+h})\ge0$. Inequality (4) now bounds $e_j$ by $(1+O_k(J^{-2}))e^{u_j}-1$. We also have $e_j=O_k(1)$ from the fixed-$\Lambda$ version of (2). Using the first bound for $u_j\le1$ and the second for $u_j>1$ gives $e_j\ll_k u_j+J^{-2}$. The lower bound $e_j\ge0$ counts the subsets of a maximum progression-free set.

Each $u_j$ is a sum of $2h$ successive nonnegative drops of $\log d_i$. Each drop occurs in at most $2h$ of these sums. Consequently
$$
 \sum_{j=J}^{2J-1}u_j\le2h\log(d_{J-h}/d_{2J+h})\ll_k J^\beta\log J,
$$
since $d_{J-h}\le1$ and the Behrend–Rankin bound gives $-\log d_{2J+h}\ll_k J^\beta$. This proves (1). To obtain a single density-one set of good exponents, take $J$ through powers of two and exclude those $j$ with $u_j>J^{-(1-\beta)/2}$. The same count of exceptions applies, and (4) also gives final containers of size $(1+o(1))r$ throughout the retained shells. [Related dyadic scale estimates](scales-and-distribution.md)

## Consequences for the extremal problem

At these lengths a uniformly random progression-free subset of $[n]$ has size $(1/2+o(1))r_k(n)$ in probability. For fixed $\epsilon>0$, pad each final container to $\lceil(1+o(1))r\rceil$ positions and apply the two-sided binomial tail bound to the number of subsets with sizes outside $[(1/2-\epsilon)r,(1/2+\epsilon)r]$. The upper bound per container is $2^{(1-c_\epsilon)r}$ for all sufficiently large $n$. There are $2^{o(r)}$ containers and at least $2^r$ progression-free subsets overall.

There is also an all-length conditional deduction. Suppose that for some $L(n)\to\infty$ with $L(n)\log n=o(n)$, the extremal density changes by a factor $1+o(1)$ between $n$ and $\ell=\lfloor n/(L(n)\log n)\rfloor$. Then (4) gives $\log_2 I(n)\sim r_k(n)$ at all lengths. In particular any proposed equivalent of the form $cn(\log n)^a\exp[-b(\log n)^\theta]$, with fixed $c,b>0$, $a\in\mathbb R$, $0<\theta<1$, would imply the all-length count, by taking $L(n)=\log n$. No such equivalent for $r_3(n)$ is known.
