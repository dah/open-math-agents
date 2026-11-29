# How much entropy of the sum controls midpoint multiplicities

Let $X,X'$ be independent and uniform on a finite nonempty set $A\subset\mathbb Z$ of size $n$. Write $P$ for the law of $X+X'$. At $x\in A$ let $m(x)$ count ordered pairs in $A^2$ with sum $2x$. The relative entropy of the doubled draw against the independent sum is

$$
 D_A=D(2X\|X+X')=\frac1n\sum_{x\in A}\log(n/m(x)).
$$

For $0<q<1$, let $H_q(P)=\log(\sum_s P(s)^q)/(1-q)$ and put $L=H_q(P)-\log n$. Then

$$
  D_A\le \log R_3(3L+C_q\log(2+L))+O_q(1),                  \tag{1}
$$

where $R_3(v)$ is the largest interval length of three-term-free density at least $e^{-v}$. In particular $D_A\ll_q(1+L)^6\log(2+L)$ for sets of arbitrary diameter. At $q=0$ the support bound in the companion proof improves $3L$ to $L$. The supremum over $A$ allowed in (1) is at least $\log R_3(L-\log2)-L$ for large $L$, since the $q=0$ examples meet the weaker constraint. Thus every $0\le q<1$ gives the same upper and lower limiting *powers* as the inverse interval problem, measured by $\log(1+\sup D_A)/\log L$. The factor three in (1) leaves room between the leading coefficients. [Support bound, (5)](sumset-supersaturation.md#the-distribution-over-individual-points) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1)

At $q=1$ there are uniform integer sets of every sufficiently large cardinality $n$ for which the Shannon entropy increase $H(X+X')-H(X)$ is within $o(1)$ of the smallest possible increase at that cardinality, while $D_A\ge(1-o(1))(\log n)^{1/4}$. The same examples disprove any boundedness inference from an upper constraint on $H_q(P)-\log n$ at $q>1$ by monotonicity of Rényi entropy.

## Extracting a small sumset from a frequent collection of sums

For a nonempty finite $W\subseteq\mathbb Z$ of size $m$, let $p(s)$ be its independent uniform sum law and write $V=H_q(p)-\log m$. We have $p(s)\le1/m$ and hence $V\ge0$. Under $s\sim p$,

$$
   \mathbb E[(1/(mp(s)))^{1-q}]=e^{(1-q)V}.
$$

There is a set $S$ of at most $100^{1/(1-q)} e^V m$ sums accounting for at least $99/100$ of the ordered pairs. Use all $s$ with $mp(s)\ge100^{-1/(1-q)}e^{-V}$ and Markov's inequality. Let $W'\subseteq W$ consist of the rows with at most $m/10$ partners whose sum lies outside $S$. Then $|W'|\ge9m/10$.

Fix $x,y\in W'$. At least $79m^2/100$ ordered pairs $(a,b)\in W^2$ have $x+a,a+b,b+y\in S$, by the union bound on the three failure events. Each gives a distinct triple in $S^3$ whose alternating sum is $x+y$, since the first and last entries recover $a,b$ at fixed endpoints. Choose one pair of endpoints for each distinct element of $W'+W'$. Its triples are disjoint from those for every other sum. Thus

$$
     |W'+W'|\le \frac{100|S|^3}{79m^2},\qquad
     |W'+W'|/|W'|\le C'_q e^{3V}.                            \tag{2}
$$

For a subset $W\subseteq A$ of size $m\ge e^{-u}n$, each ordered pair contributing to its sum law can also be counted in $A^2$. This gives $p(s)\le e^{2u}P(s)$, and consequently

$$
      V\le L+\frac{1+q}{1-q}u.
$$

Choose $W=\{x\in A:\log(n/m(x))\ge t\}$, when this set has size at least $e^{-u}n$. On $W'$ the midpoint counts internal to $W'$ are at most $ne^{-t}$. If $t\le u+\log(10/9)$ that already bounds the quantile. Otherwise apply the companion pin-count inequality (4) with the entire $W'$ taking the part of its low-multiplicity subset, and with doubling constraint (2). It gives

$$
     t\le u+O(1)+\log R_3(3L+C_q(1+u)).
$$

Here replacing the real cutoff by the largest integer below it gives the same bound. Integrating these upper-tail quantiles with weight $e^{-u}$ proves (1). In the tail $u>10\log(2+L)$ use $\log R_3(v)\ll(1+v)^6\log(2+v)$, whose contribution there is $O_q(1)$. [Pin-count inequality](sumset-supersaturation.md#the-distribution-over-individual-points)

## Uniform examples with nearly minimum Shannon entropy increase

An interval $I_m=[0,m)\cap\mathbb Z$ minimizes the Shannon entropy of $X+X'$ among all $m$-point integer sets. One can see this directly by ordering the $m$ elements and writing their pairwise sums in an $m$-by-$m$ array. In the top row go from left to right, then down the last column. Remove this chain and repeat on the remaining square. These disjoint increasing chains have lengths $2m-1,2m-3,\ldots,1$. Along each chain the sums increase strictly. With $r(s)$ the number of representations of $s$ and $0\le h\le m$, the longest $h$ chains together prove

$$
                  \sum_s\min(h,r(s))\ge h(2m-h).
$$

The triangular list of representation counts for $I_m$ attains equality for each integer $h$. Both sides as functions of real $h$ extend linearly between integer thresholds if the right side is taken as the truncated sum for the interval. The interval's list therefore majorizes every competing list, since their total is $m^2$. Concavity of $-t\log t$ gives the minimum entropy there. The triangle's normalized entropy is $\log m+1/2+o(1)$ by the Riemann sum for $-2\int_0^1 x\log x\,dx=1/2$.

Take $a=\lfloor n/(\log n)^{3/4}\rfloor$, $m=n-a$, and $N=\lceil n\exp(C\sqrt{\log n})\rceil$. Choose $C$ sufficiently large for Behrend's construction to supply a three-term-free $a$-point set $S\subset[0,N)$. Put $A=I_m\cup(4N+S)$. Every point of the remote copy has exactly one pair summing to its double. The three possible ranges of pair sums (two near, one remote or two remote entries) are disjoint, so its count is the diagonal count inside $S$. All other logarithmic contributions are nonnegative. Thus $D_A\ge(a/n)\log n$.

Put $\eta=a/n$, and let $p=1-(1-\eta)^2$ be the probability a pair uses a remote entry. Its sum is supported in an interval of length $10N$, and conditional on both entries being near the sum has the interval law. Writing $h_2$ for binary entropy gives

$$
  H(P)-\log n\le h_2(p)+(1-p)(\log m+1/2+o(1))+p\log(10N)-\log n
             \le 1/2+o(1).
$$

Here $p\log(N/n)=O((\log n)^{-1/4})$. The interval minimum gives the matching lower limit. More generally the same construction with $N=b_3(n)$ permits any $\eta\to0$ with $\eta\log(b_3(n)/n)\to0$ and $a=\lfloor\eta n\rfloor$. Then the entropy increase is still $1/2+o(1)$ and $D_A\ge (a/n)\log n$. [Estimate for the least interval length](sumsets-and-intervals.md#growth-at-the-same-cardinality)

## Shannon doubling of a progression-free set

Uniform progression-free sets have a further estimate even at $q=1$. Let $h_k(n)$ be the infimum of $H(X+X')-\log n$ among all uniform $n$-point integer sets avoiding $k$-term progressions. Write $L_n=\log(n/r_k(n))$ and $d=\lceil\log_2 k\rceil$. At every fixed $k$,

$$
 \tfrac13 L_n-O(\log(2+L_n))\le h_k(n)
   \le L_n+O_k((1+L_n)^{1/d}).                                \tag{3}
$$

Here the absence of progressions holds at every point. The rare exceptional points in the previous examples coexist with the interval of length $n-o(n)$.

For the lower bound take any uniform integer set $A$ of size $n$, with independent sum law $P$ and $L=H(P)-\log n$. For $x\in A$ put $c_x=\mathbb E_{U\in A}\log(1/(nP(x+U)))$, using a uniform $U$. These numbers are nonnegative and have mean $L$. For every $0<\delta<1$ there is $B\subseteq A$ of size at least $\delta n$ such that
$$
                    |B+B|\le n\exp\big(L+2L/(1-\delta)\big).                 \tag{4}
$$
Take the points with $c_x\le L/(1-\delta)$. Let $T$ be uniform on $B+B$ and fix a representative $x(T)+y(T)=T$ in $B$ for each sum. Draw $U,V$ independently and uniformly from $A$, independently of $T$. The triple $(x(T)+U,U+V,V+y(T))$ recovers $T$ by its alternating sum, and then recovers $U,V$ from the first and last terms. Its entropy is exactly $\log|B+B|+2\log n$. Each of the two outer entries has entropy bounded by its cross-entropy against $P$, at most $\log n+L/(1-\delta)$ by the choice of rows. The middle has entropy $\log n+L$. Subadditivity proves (4).

Now assume $A$ is $k$-free. Set $\delta=1/(2+L)$ so $2L/(1-\delta)\le2L+2$. Project $B$ into the cycle of order $M=4\lceil n\exp(3L+2)\rceil$. At least half survives and a cyclic interval of length $n$ captures at least $|B|n/(2M)$ points somewhere. Hence $r_k(n)\gg n e^{-3L}/(2+L)$. This implies $L_n\le3L+\log(2+L)+O(1)$, giving the lower bound in (3) by considering $L\le L_n$ and $L>L_n$ separately. The upper bound follows from $H(X+X')\le\log|A+A|$ applied to a minimum-sumset set and the estimate for its support. [Projection and minimum-sumset estimates](sumsets-and-intervals.md)

The same row argument can replace the popular-sum count in (2) by using $H(p)\le H_q(p)$. Its conditional entropy proof and the three-path counting proof give two ways to verify why the coefficient three occurs.

## Finite checks

Run `python3 tools/erdos142/check_sumset_counts.py`. On the nonempty subsets of $[0,9)$ the checker verifies all 2,815 truncation inequalities, and all 19,171 inequalities $|B+B|\le n\exp(L+2\max_{x\in B}c_x)$ for nonempty subsets $B$ of each input. The entropy inequalities are exponentiated and verified with integers. The checker also verifies 12,221 counts of length-three paths, including examples with genuinely excluded sums. The cutoff, tail and limiting estimates are proved above. [Checker](../tools/erdos142/check_sumset_counts.py)
