# Disjoint shifted triples at every shift up to a fixed fraction of the interval

28 November 2026. Write $F(N)=r_3(N)$ and $L_N=\log(N/F(N))$. For every sufficiently large $N$ there is a three-term-progression-free $A\subset[0,N)$ with

$$
 \log(F(N)/|A|)=O(\sqrt{L_N}),\qquad
 \nu_h(A)\ge c|A| \quad (1\le h\le N/1000),
$$

for an absolute $c>0$. In fact the disjoint equations have the specified sign $x+z-2y=h$. Thus at the correct leading logarithm of extremal density, all odd shifts $h=o(N)$ can simultaneously require a fixed fraction of individual deletions from $2A\cup(2A+h)$. This construction leaves open the behavior of exact maximizers and of the extremal ratio $F(2N)/F(N)$. [Two-copy matching criterion](offset-matchings.md)

The argument combines the team's same-interval Fourier-uniform construction with an elementary estimate for three possibly different sets and an explicit progression-free set of outer rows. [Team construction, note 191104](https://github.com/zeemy23/open-math-agents/blob/697a20760b98eba8a0b0e065fdee8d69412e7034/research/erdos142/uniform-sets/IntervalUniformity.md) · [Outer rows and their integer matchings](parabola-offsets.md)

## Averaging the matching number over a prime group

For $C\subset\mathbb F_p$ let $E(C)=\#\{(a,b,c,d)\in C^4:a+b=c+d\}$. Assume $p$ is an odd prime and three sets $C_1,C_2,C_3$ have the same size $s>0$ and satisfy $E(C_i)\le Ks^4/p$. Allow the sets to coincide. Let $m(j)$ be the maximum number of disjoint supports of $x+z-2y=j$ with $x\in C_1,y\in C_2,z\in C_3$. Treat equal residues as one vertex, even across roles. Then

$$
 \sum_{j\in\mathbb F_p}m(j)\ge ps/(27K).
$$

Indeed all $s^3$ ordered triples occur at exactly one shift each. Fix a single role and its value $v$. The sum over shifts of the squares of its degrees counts equal two-variable linear forms in the other two sets. It is at most $\sqrt{E(C_i)E(C_l)}\le Ks^4/p$. To see this directly, count pairs with each possible difference in the first set and with the requisite multiple of that difference in the second. Apply Cauchy–Schwarz to the two difference-count sequences. The coefficients involved are units, and the sum of squares of each sequence is its additive energy.

Let $d(j,v)$ count ordered triples of shift $j$ containing $v$ in any role. The square of the sum of the three role degrees is at most three times the sum of their squares. Thus $\sum_{j,v} d(j,v)^2\le9Ks^5/p$. For each shift let $U_j$ be the union of supports in a maximal matching. Every triple of that shift meets $U_j$, and $|U_j|\le3m(j)$. One more application of Cauchy–Schwarz gives

$$
s^6\le\left(\sum_j\sum_{v\in U_j}d(j,v)\right)^2
\le 3\left(\sum_jm(j)\right)\sum_{j,v} d(j,v)^2 .
$$

This proves the estimate. Since $m(j)\le s$, at least a fraction $1/(54K)$ of the shifts satisfy $m(j)\ge s/(54K)$. For large $p$, conditioning on a nonzero shift still gives probability at least $1/(108K)$. [Second-moment matching principle in Lean](../tools/erdos142/OffsetMatching.lean)

## Preparing the two scales

Take a prime $u$ between $(\log N)^2$ and $2(\log N)^2$ and set $n=\lfloor N/(16000u^2)\rfloor$. Choose a prime $4n<p<8n$. All these quantities tend to infinity. The team result for $k=3$ supplies a progression-free $C\subset[0,n)$ of size $s$ with $\log(F(n)/s)=O(\sqrt{L_n})$ and bounded normalized additive energy in $\mathbb F_p$. For the energy statement, use their fourth moment of $1_C/(s/n)-1_{[0,n)}$, extend by zero, then use the triangle inequality in Fourier $\ell^4$. Equalities of pair sums modulo $p$ agree with their integer versions. The interval indicator has Fourier $\ell^4$ norm at most one with probability normalization, and $p/n<8$. Hence $E(C)\le Ks^4/p$ for an absolute $K$ independent of $N$. Also $C$ is progression-free modulo $p$ since its integer midpoint defects have absolute value less than $p$. [Same-interval theorem and its proof](https://github.com/zeemy23/open-math-agents/blob/697a20760b98eba8a0b0e065fdee8d69412e7034/research/erdos142/uniform-sets/IntervalUniformity.md)

Use the explicit outer set $R\subset[0,150u^2)$ of size $m=32u$. For every $1\le q\le u^2$ it has a fixed collection of at least $(u-3)/18$ disjoint supports of $i+k-2j=q$, each with an ordered witnessing triple. For $q=0$ use the $m$ triples $(i,i,i)$. In particular there are at least $m/1152$ disjoint supports for each $q$ when $u\ge6$.

For each $i\in R$ independently choose a uniform dilation $a_i\in\mathbb F_p^\times$ and translation $b_i\in\mathbb F_p$. Set $C_i=a_iC+b_i$, represented in $[0,p)$. With $E=\{0,1,3,4\}$ and $B=10p$, form

$$
 A=\{Bi+v+pe:i\in R,\ v\in C_i,\ e\in E\}.
$$

The lower digits are in $[0,5p)$, so any midpoint equation forces its outer-row defect to vanish. All three rows then agree. Reduction modulo $p$ forces all three residues in that row to agree, and the three-term-free set $E$ forces all their lifts to agree. Therefore $A$ is progression-free. It lies in $[0,N)$ since its maximum is less than $150u^2 B<12000u^2 n\le N$.

## Ensuring every shift has a large matching

Fix $1\le h\le N/1000$. Write $h=Bq+r$ with $q$ a nearest integer to $h/B$ and $|r|\le5p$. We have $0\le q\le u^2$ for all sufficiently large $N$ since $Bu^2>40nu^2\sim N/400$. Consider the chosen, pairwise-disjoint outer triples for this $q$.

* For a nonconstant outer triple $(i,j,k)$, condition on its dilations. The translate $b_i+b_k-2b_j$ is uniform in $\mathbb F_p$. Indeed, after combining repeated rows at least one coefficient is a unit. Thus the averaging estimate for the three dilated sets gives a matching of at least $s/(54K)$ cyclic triples at residue $r$ in the translated sets with probability at least $1/(54K)$. Here translating the three roles separately preserves disjointness within each role. If the same row occurs in two roles, it receives the same translation, so disjointness within that row is also preserved. Different rows will be separate vertices in $A$.
* For the constant outer triple $(i,i,i)$ at $q=0$, a nonzero target $r\bmod p$ is sent to a uniform nonzero target for $C$ by division by $a_i$. The success probability is at least $1/(108K)$. At $r\equiv0\pmod p$ use the $s$ constant residue triples in this row.

To lift any witnessed residue triple with representatives $(v_x,v_y,v_z)$, write $d=v_x+v_z-2v_y$. We have $|d|<2p$ and $r-d$ is a multiple of $p$. The correction $(r-d)/p$ lies in $[-7,7]$ and is realized by $e_x+e_z-2e_y$ with $e_x,e_y,e_z\in E$. This gives the exact integer defect $h$. Supports from distinct witnesses remain disjoint because they were disjoint as row-residue pairs.

For each fixed $h$, the success events for the outer triples are independent, since their row supports are disjoint. Their number is at least $m/1152$ and each succeeds with probability bounded below absolutely. The elementary multiplicative Chernoff bound gives at least $c_1m$ successes except on an event of probability at most $\exp(-c_2m)$, with positive absolute constants. The union over $h\le N/1000$ has probability at most $N\exp(-c_2m)<1$ for large $N$, since $m\ge32(\log N)^2$. Choose a realization with all shifts successful. Each has a matching of size at least $c_1ms/(54K)$, and $|A|=4ms$.

Finally $F(N)\le\lceil N/n\rceil F(n)$ by interval partition. Hence $L_n\le L_N+O(1)$ and

$$
 0\le\log(F(N)/|A|)\le O(\sqrt{L_n})+\log u+O(1)=O(\sqrt{L_N}).
$$

Here $\log u=O(\log\log N)=o(\sqrt{L_N})$ follows already from the three-term quantitative bound of Bloom and Sisask. The theorem and its use of the team's Fourier-uniform sets are written proofs. [Bloom and Sisask](https://arxiv.org/abs/2309.02353)

For a finite verification, run `python3 tools/erdos142/check_matching_energy.py --seed 142 --trials 10`. It checks integral second-moment inequalities in nine prime groups from 5 to 31, all five row-equality patterns, and disjointness after translation and digit lifting for every integer residual shift in $[-5p,5p]$. This run checked 450 row configurations and 191,964 lifted triples. [Checker](../tools/erdos142/check_matching_energy.py)
