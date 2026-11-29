# Equal difference counts at and near extremal size

Two finite integer sets are homometric if they have the same number of ordered pairs of each signed difference. They then have identical Fourier magnitudes at every real frequency. Already in a 23-point interval, an exact three-term extremizer has a homometric partner containing progressions. At arbitrarily large lengths the discrepancy persists even for sets approaching extremal size in the following sense.

Fix $k\ge3$ and any function $w(N)\to\infty$. For all sufficiently large $N$ there are homometric $A,B\subset[0,N)$ of the same size $\ge r_k(N)/w(N)$ such that $A$ is $k$-term-free. For **every** fixed $j\ge3$, the size of the largest $j$-term-free subset of $B$ is $o(|B|)$. The same sequence of pairs works simultaneously for all these $j$. The construction gives the quantitative bound (2) below. It uses only the ordinary finite-interval extremal function and Szemerédi's theorem. [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245)

## A finite maximizer

In $[0,23)$ take
$$
 A=\{0,1,3,12,13,15,19,20,22\},\qquad
 B=\{0,1,3,7,8,10,19,20,22\}.
$$
They are the respective direct sums of $\{0,1,3\}$ with $\{0,12,19\}$ and its reflection $\{0,7,19\}$. Reflecting a summand preserves every difference count. $A$ is three-term-free. The increasing triples of $B$ are $(0,10,20)$ and $(1,10,19)$. Exhaustion of all $\binom{23}{10}=1{,}144{,}066$ ten-point masks gives $r_3(23)=9$. Each mask has a common set bit with its shifts by $h$ and $2h$ for some $1\le h\le11$.

The least diameter for any pair with differing three-term-freeness is 13. Witnesses are $\{0,1,4,5,11,13\}$ and $\{0,1,2,6,10,13\}$. Their positive difference counts are two at 1 and 4, and one at every other distance through 13. The first is even three-term-free modulo 19. Minimality follows by grouping all masks containing both endpoints for every smaller diameter by their full list of difference counts. [Exact enumeration and witnesses](../tools/erdos142/check_homometric.py) · [Lean finite checks](../tools/erdos142/Homometric.lean)

## Putting an arbitrary pattern in one of two partners

Given a finite $T=\{t_0,\ldots,t_{K-1}\}\subset[0,H]$ of distinct integers, with $K\ge2$, one can realize $T$ inside one member of a homometric pair while the other member is three-term-free. Both have $K^2$ points and, after translations, fit in an interval of length $O((H+1)K^4)$.

Choose a prime $p\ge\max(K,5)$ with $p=O(K)$ and form
$$
 e_i=\sum_{j=1}^4 (i^j\bmod p)(4p)^{j-1},\quad
 D=2H+1,\quad U=\{De_i+t_i\},\quad V=\{De_i\}.
$$
Every sum of four tags $e_i$, allowing repetition, determines its multiset of indices. No base-$4p$ digit carries in such a sum. The digits give the first four power sums modulo $p$, which determine the four elementary symmetric functions by Newton's identities since $p>4$. The resulting monic polynomial determines its multiset of roots and the indices are distinct residues.

Take $A_0=U+V$ and $B_0=U-V$. Both sums have unique representations. For a sum, equality forces the low terms $t_i$ to agree modulo $D$, fixing $i$ and then the other index. The same argument applies to a difference, including diagonal pairs, which produce the points of $T$. For the difference counts use the involution
$$
 (u_i+v_j)-(u_s+v_t)=(u_i-v_t)-(u_s-v_j).
$$

Suppose $x+z=2y$ in $A_0$. The relation on the low terms holds as an integer by $D>2H$, so it also holds on the sums of tags. Let $I_x,I_y,I_z$ denote the two-element multisets indexing those sums. Four-tag uniqueness gives $I_x+I_z=2I_y$ as multisets. If $I_x=I_z$, then all three multisets agree. Their fiber has at most two points, so $x=y=z$. Otherwise $I_y=\{i,j\}$ with $i\ne j$ and the two endpoint multisets must be $\{i,i\},\{j,j\}$. The low terms of the endpoints are $t_i,t_j$, while that of $y$ is one of $t_i,t_j$. These two distinct integers cannot average to either endpoint. This proves three-term-freeness. The diameter estimate follows from $\max e_i=O(p^4)$.

## Transferring to an arbitrary interval

Apply the construction to $T=[0,K)$, translate both sets to fit in $[0,W]$ with $W=O(K^5)$, and put $q=2W+1$. The translate of $T$ in $B_0$ remains a consecutive interval. Let $m\ge1$, $q^m\le N/2$, $M=\lfloor N/q^m\rfloor$, and take a $k$-term extremizer $S\subset[0,M)$. Use the following sets in $[0,N)$,
$$
 A=q^m S+\sum_{i=0}^{m-1}q^i A_0,\qquad
 B=q^m S+\sum_{i=0}^{m-1}q^i B_0.
$$
The expressions are unique by base-$q$ expansion. The difference multiplicities are convolutions of the signed difference multiplicities of each digit, hence agree at every integer, even at shifts where several digit differences contribute.

A midpoint equation in $A$ implies a genuine midpoint equation in its low digit because its defect has absolute value at most $2W<q$. Three-term-freeness of $A_0$ makes those three digits equal. Apply this at every adjacent triple of any proposed $k$-term progression, and repeat after stripping each common low digit. A nonconstant progression would survive in $S$, which is impossible. Partition $[0,N)$ into intervals of length at most $M$ to obtain $r_k(M)\ge r_k(N)/(3q^m)$. Therefore
$$
 |A|=|B|=K^{2m}r_k(M)\ge\tfrac13(K^2/q)^m r_k(N). \tag{1}
$$

A uniform element of $B$ has independent uniform low digits. Each hits the distinguished $K$-point interval with probability $1/K$. Partition words with at least one hit by the first such coordinate and by all their other coordinates, including the outer digit. Each part is a full $K$-term progression with fixed common difference $q^i$. Its intersection with a $j$-term-free subset contains at most $r_j(K)$ points. Thus any such subset $B'$ satisfies
$$
 \frac{|B'|}{|B|}\le \frac{r_j(K)}K+(1-1/K)^m . \tag{2}
$$

Finally let $s=\min(\log w(N),\tfrac12\log N)$, $K=\lfloor\sqrt s\rfloor$ and $m=\lceil K\log K\rceil$. Then $m\log q=O(\sqrt s(\log s)^2)=o(s)$, so (1) yields the claimed size. In (2) the second term is at most $1/K$. The first tends to zero for every fixed $j$ by Szemerédi's theorem. For $j=3$ it is $\ll\exp[-c(\log K/\log\log K)^{1/6}]$. [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1)

Run `python3 tools/erdos142/check_homometric.py` for the finite results, both signed difference multisets for the general family at $3\le K\le16$, and an irregular target. In the pinned formal-conjectures checkout, `lake env lean -DwarningAsError=true /path/to/Homometric.lean` checks the small difference counts, the modulo-19 property and the switch identity. The transfer to all $N$ is a written proof.
