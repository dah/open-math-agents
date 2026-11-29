# Counting progressions when only the number of sums is known

Fix $k\ge3$. For a nonempty finite integer set $A$ of size $n$, let $T_k(A)$ count ordered pairs $(a,d)$ with $a,a+d,\ldots,a+(k-1)d\in A$, allowing negative and zero steps. Put

$$
  \Gamma_k(K)=\inf_{|A+A|\le K|A|}\frac{T_k(A)}{|A|^2},\qquad
  R_k(L)=\max\{N\ge1:r_k(N)\ge Ne^{-L}\}.
$$

The infimum ranges over all such integer sets, of any size and diameter. Szemerédi's theorem makes $R_k(L)$ finite for $L\ge0$. For real $K\ge4$,

$$
  \frac{K}{2R_k(\log(32K))}\le \Gamma_k(K)
       \le \frac{K}{4R_k(\log(K/4))}.                          \tag{1}
$$

Both estimates continue to hold if the infimum is restricted to $|A|\ge n_0$, with any prescribed $n_0$. Thus the worst possible proportion of ordered progressions under a doubling constraint is governed, to within constant shifts of log density, by the same inverse function as the interval problem. For example, if $\log R_k(L)\sim c L^a$ for some $a>1$, then $\log(1/\Gamma_k(e^L))\sim c L^a$, and conversely. This last claim follows by shifting $L$ by constants in (1). The estimate also holds with a positive regularly varying comparison function growing faster than $L$. [Proof of the midpoint projection used below](sumsets-and-intervals.md)

## Sampling after projection

Let $|A+A|\le Kn$. Choose a prime $P$ with $4Kn<P\le8Kn$. Such a prime follows from Bertrand's postulate applied to $\lfloor4Kn\rfloor$, also for real $K$. From the midpoint projection into $\mathbb Z/P$ take a good set $Y\subseteq A$ with $|Y|\ge n/2$. Its image $B$ has the same size. Every ordered nonconstant cyclic progression in $B$ lifts to an ordered integer progression in $Y$ by its consecutive midpoint equations. Two different image progressions have different lists of preimages because their first two labels determine the ordered progression. Thus $B$ has at most $T_k(A)-n$ ordered nonconstant progressions.

Take a uniform affine image of $[0,H)$ in $\mathbb F_P$, for $1\le H\le P$. Each point is captured with probability $H/P$ and each pair of distinct points with probability $H(H-1)/(P(P-1))$. Deleting one point per captured nonconstant progression gives an ordinary $k$-free set on pulling back to $[0,H)$. Any ordinary progression in that interval would otherwise have produced a nonzero modular step in the sample. In particular,

$$
  r_k(H)\ge \frac HP\left(\frac n2-
    (T_k(A)-n)\frac{H-1}{P-1}\right).                         \tag{2}
$$

Write $T=T_k(A)$ and take $H=\lfloor Pn/(4T)\rfloor$. We have $n\le T\le n^2$, since the first two terms determine an ordered progression, so $1\le H\le P$. The second term in the parentheses costs at most $n/4$ because $(H-1)/(P-1)\le H/P$. It follows that $r_k(H)/H\ge n/(4P)\ge1/(32K)$. Also $H\ge Pn/(8T)\ge Kn^2/(2T)$. Therefore $H\le R_k(\log(32K))$ gives the first inequality of (1).

For an example of any desired size, choose $N=R_k(\log(K/4))$ and a $k$-free $X\subset[0,N)$ of size $b=r_k(N)\ge4N/K$. For any positive integer $t$ put $A=[0,t)+2tX$, using only integer points. Then $|A|=tb$ and $|A+A|\le(2t-1)(2N-1)\le4tN\le K|A|$. Every ordinary progression in $A$ stays in a single block. Indeed, the low digits of any adjacent midpoint equation have signed defect of magnitude less than $2t$ and divisible by $2t$. The high digits consequently form an ordinary progression in $X$ and must all be equal. The ordered count is exactly $bT_k([0,t))\le bt^2$. Thus $T_k(A)/|A|^2\le1/b\le K/(4N)$, proving the second inequality of (1), also with $n_0$ imposed.

## The distribution over individual points

For any position $0\le j<k$, write $m_j(x)$ for the number of signed steps $d$ whose progression lies in $A$ and has $x$ at position $j$. The zero step is included. For any nonempty specified $W\subseteq A$ the projection can be chosen with at least $|W|/2$ good points of $W$. This follows by averaging the pin-wise probability proved in the projection lemma, using the same possible endpoint sums $A+A$. If $m_j(x)\le h$ on $W$, the image of those points has at most $|B|(h-1)$ ordered nonconstant progressions, since all terms lie in the image, each lifts and its $j$th position belongs to $W$. Repeating the affine sample with $H=\lfloor P/(2h)\rfloor$ gives, for $1\le h\le n$,

$$
    \frac{r_k(H)}H\ge\frac{|W|}{4P},\qquad H\ge \frac P{4h}.  \tag{3}
$$

In particular, if at least $e^{-u}n$ points have $\log(n/m_j(x))\ge t$, where $0\le t\le\log n$, then for $K\ge1$ with $|A+A|\le Kn$,

$$
 t\le \log R_k(\log K+u+\log32)-\log K .                    \tag{4}
$$

Use (3) with $h=\lfloor ne^{-t}\rfloor$. Then $H\ge Kn/h\ge K e^t$ and $r_k(H)/H\ge e^{-u}/(32K)$.

For $k=3$ and $j=1$ this yields an intrinsic relative entropy bound. Take $X,X'$ independent and uniform on $A$, and write $D$ for the relative entropy of $2X$ against $X+X'$. Pointwise its logarithmic ratio is $\log(n/m_1(x))$. Define $E_+(L)$ as the supremum of $D$ over all finite integer sets with $|A+A|/n\le e^L$. The upper-tail quantile inequality (4) gives, for large $L$,

$$
  \log R_3(L-\log2)-L\ \le E_+(L)
   \le \log R_3(L+C\log(2+L))-L+O(1).                       \tag{5}
$$

For the lower bound take an interval extremizer at $R_3(L-\log2)$. Its sumset has at most twice the interval length, its doubling satisfies the constraint and its divergence equals the logarithm of its cardinality. For the upper bound, integrate (4) at tail fraction $e^{-u}$ against $e^{-u}\,du$. Raghavan's upper bound gives $\log R_3(v)\ll(1+v)^6\log(2+v)$. The part of the integral with $u>10\log(2+L)$ is $O(1)$ by this polynomial bound. Monotonicity bounds the other part by the upper side of (5). This extends the interval entropy comparison to sets of unrestricted diameter under the single support constraint $|A+A|/|A|\le e^L$. [Interval calculations and the probability convention](pinned-entropy.md) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1)

## Finite checks

Run `python3 tools/erdos142/check_sumset_counts.py`. The checker compares the complete ordered progression lists for 3,944 separated-block constructions, using all eligible nonempty subsets of $[0,9)$ at lengths three through five and widths one through four. It also exhausts 13,752 affine samples in the prime cycles of orders 11 and 17, checking each two-point count and its use as an upper bound for capturing entire progressions. All calculations are deterministic. [Checker](../tools/erdos142/check_sumset_counts.py)
