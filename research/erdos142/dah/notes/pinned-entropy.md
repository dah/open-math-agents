# Inverse extremal density and the entropy of pinned sums

For a nonempty $A\subset[0,N)$ set $K=|A|$, $L_A=\log(N/K)$ and $m_A(x)=|\{(y,z)\in A^2:y+z=2x\}|$. If $X,X'$ are independent uniform draws from $A$, then
$$
 D(2X\,\|\,X+X')=\frac1K\sum_{x\in A}\log\frac K{m_A(x)} .
$$
Here $2X$ is the dilate, $D$ is relative entropy between the indicated laws, and logarithms are natural. A three-term-free set attains the largest conceivable value $\log K$ at every pin. Write
$$
 R(L)=\max\{N:r_3(N)\ge Ne^{-L}\},\qquad
 E(L)=\sup_{L_A\le L}D(2X\,\|\,X+X').
$$
The supremum includes every positive interval length. We obtain, with an absolute constant $C$,
$$
 \log R(L)-L\le E(L)\le\log R(L+C\log(2+L))+O(1). \tag{1}
$$
Consequently $E(L)$ and $\log R(L)$ have the same upper and lower limiting ratios to every positive regularly varying function $g(L)$ with $L=o(g(L))$. The two inverse-density exponents and any leading coefficient in such a comparison can therefore be studied through bounds for the relative entropy of arbitrary uniform integer sets. Determining those bounds sharply remains open.

The known estimates give $E(L)\ll (1+L)^6\log(2+L)$ and $\liminf E(L)/L^2\ge(2.188813488134\ldots)^{-2}$, with the exact lower coefficient as defined by the block volume. For the lower inequality take $\log N$ just below $L^2/(4\log(1/A_*))$, where $A_*$ is the normalized area in the cited construction. [Integer lower bound](nested-three-term-block.md) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2603.27045v3#S1)

## Sampling a progression through pins of low multiplicity

The finite argument works at every position $j$ of a fixed $k$-term progression. For $x\in A$, let $m_j(x)$ count signed integer differences placing $x$ at position $j$ and all $k$ terms in $A$, including the zero difference. For $1\le h\le K$, put $B=\{x\in A:m_j(x)\le h\}$. Choose a prime $2N<P<4N$ and assume $k\le P$. For any $1\le M\le P$,
$$
 r_k(M)\ge \frac{|B|M}{P}
 \left(1-\frac{(h-1)(M-1)}{P-1}\right). \tag{2}
$$
Indeed choose a uniformly random affine copy of $[0,M)$ in $\mathbb F_P$ with nonzero slope. Each point is hit with probability $M/P$ and each pair of distinct points with probability $M(M-1)/(P(P-1))$. An entire nonconstant modular progression in $B$ lifts to an ordinary one because each adjacent second difference is divisible by $P$ and has absolute value less than $2N$. There are at most $|B|(h-1)$ such ordered progressions. Delete one point from each captured progression. Pulling back the surviving points to $[0,M)$ preserves progression-freeness. The expected number of sampled vertices minus the expected number of captured progressions gives (2).

For three terms write $Z(x)=\log(K/m_A(x))$. Suppose at least $e^{-u}K$ points satisfy $Z(x)\ge t$, with $0\le t\le\log K$. Take $h=\lfloor K e^{-t}\rfloor$ and $M=\lfloor Pe^t/(2K)\rfloor$. The last factor of (2) is at least $1/2$, and $M\ge Pe^t/(4K)$. Hence $r_3(M)/M\ge\exp(-L_A-u)/8$ and
$$
 t\le\log R(L_A+u+\log 8)-L_A+\log 2 . \tag{3}
$$
One may integrate the upper-tail quantiles of $Z$ by putting the tail fraction equal to $e^{-u}$. This gives
$$
 \mathbb E Z\le \log 2-L_A+
       \int_0^\infty e^{-u}\log R(L_A+u+\log 8)\,du .
$$
Raghavan's theorem implies $\log R(v)\ll(1+v)^6\log(2+v)$. The integral above $u=10\log(2+L)$ is $O(1)$ for all $L_A\le L$. Monotonicity bounds the rest by the right side of (1). The lower bound there follows by using an extremizer at $R(L)$. Regular variation gives $g(L+C\log(2+L))/g(L)\to1$, and this shift is an increasing bijection on a tail. These facts give both limiting-ratio conclusions.

## Arbitrary probability laws with a Rényi entropy constraint

For a law $P$ on $[0,N)$ and fixed $q>1$, put $H_q(P)=\log(\sum_xP(x)^q)/(1-q)$. Let $E_q(L)$ be the supremum of $D(2X\|X+X')$ over all such laws with $\log N-H_q(P)\le L$. Then
$$
 E(L)\le E_q(L)\le (1+O(1/L)) E(L+C_q\log(2+L))+O_q(\log(2+L)) . \tag{4}
$$
This gives the same inverse-density exponent and limiting-ratio comparisons for nonuniform laws.

For $L\ge1$, split the support into bins $A_i$ where $i\Delta\le\log(NP(x))<(i+1)\Delta$ and $\Delta=1/(1+L)$. Write $p_i=P(A_i)$, $L_i=\log(N/|A_i|)$ for nonempty bins. Within a bin $P(x\mid A_i)$ is at most $e^\Delta/|A_i|$. Using just pairs inside that bin for the convolution lower bound gives
$$
 \log\frac{P(x)}{(P*P)(2x)}
    \le\log\frac{|A_i|}{m_{A_i}(x)}+\log(1/p_i)+2\Delta .
$$
Averaging bounds $D$ by $e^\Delta\sum_i p_i E(L_i)+H((p_i))+2\Delta$, since the first term on the right is nonnegative.

Here are tail estimates for this sum. With $X\sim P$ and $Y=\log(NP(X))$, we have $\Pr(Y<-t)\le e^{-t}$ and $\Pr(Y>L+t)\le e^{-(q-1)t}$ for $t\ge0$. The second follows from $\mathbb E e^{(q-1)Y}\le e^{(q-1)L}$. A bin has $L_i\le(i+1)\Delta+\log(1/p_i)$. Outside the two tails $i\Delta<-t/2-\Delta$ and $i\Delta>L+t/2$, there are $O(1+(L+t)/\Delta)$ possible indices. If $L_i>L+t$ within this range its mass is at most $e^{\Delta-t/2}$. Thus for the random bin index $I$,
$$
 \Pr(L_I>L+t)\ll (1+(L+t)/\Delta)e^{-c_qt}
$$
for some $c_q>0$. Using the polynomial upper bound on $E$ already proved, the contribution to $\sum p_i E(L_i)$ from $L_i>L+C_q\log(2+L)$ is $O_q(1)$ for sufficiently large $C_q$. The tails of $Y$ also give $\mathbb E|I|\ll_q(1+L)/\Delta$. Comparing its entropy with the probability proportional to $\exp[-|i|\Delta/(1+L)]$ gives $H(I)=O_q(\log(2+L))$. This proves (4). Uniform distributions supply its lower inequality.

In contrast, a bounded Shannon entropy deficit alone allows the divergence to grow without bound. For $4\mid N$, use a mixture of the uniform law in the first quarter of $[0,N)$ and the uniform law on a three-term-free set $S$ in the last quarter of size $\ge N\exp(-C\sqrt{\log N})$. Give $S$ mass $\eta=1/\sqrt{\log N}$. Then $H(X)\ge\log N-O(1)$ by the entropy formula for disjoint mixtures. For $x\in S$ the only pair in the support summing to $2x$ is $(x,x)$. These pins contribute $\eta\log(|S|/\eta)$ to the divergence. The contribution from the other pins is at least $(1-\eta)\log(1-\eta)$ by the log-sum inequality. Thus $D(2X\|X+X')\ge(1-o(1))\sqrt{\log N}$.

Run `python3 tools/erdos142/check_pinned_entropy.py` for exact finite checks of (2) for three and four terms, at every pin position, and for the affine-plane sampling used in the companion finite-field result. [Checker](../tools/erdos142/check_pinned_entropy.py) · [Sharp finite-field entropy constant](cap-entropy.md)
