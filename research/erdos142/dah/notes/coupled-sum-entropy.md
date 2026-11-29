# Sum entropy and the shortest interval supporting a progression-free set

Fix $k\ge3$. Write $b_k(n)$ for the shortest integer interval supporting $n$ points without a nonconstant $k$-term progression. For a finite law $P$ on the integers, let $H_*(P)$ be the largest Shannon entropy of $Y+Z$ among all joint laws with both marginals equal to $P$. Use natural logarithms. If $U_A$ is uniform on $A$, then

$$
 \frac{b_k(n)}{36e}\ \le\
 \inf_{\substack{|A|=n\\A\ k\text{-free}}}\exp H_*(U_A)
 \ \le\ 2b_k(n)-1.                                                    \tag{1}
$$

There is also a comparison at prescribed entropy, allowing arbitrary weights on progression-free supports. Put $L_n=\log(n/r_k(n))$, $\gamma=1/\lceil\log_2 k\rceil$, and $n=\lfloor e^h\rfloor$. For every $h\ge0$,

$$
 \inf_{\substack{H(P)=h\\ \operatorname{supp}P\ k\text{-free}}}
           [H_*(P)-h] = L_n+O_k((1+L_n)^\gamma).                     \tag{2}
$$

Thus the minimum entropy increase divided by $L_n$ tends to one as $h\to\infty$. For independent copies $X,X'$ of any such law, $H(X+X')-h\ge L_n/3-O_k((1+L_n)^\gamma)$. The finite-set comparison with $b_k$ and a support bound at cardinality $n$ are the combinatorial inputs. [Integer sumset projection](sumsets-and-intervals.md)

## A dual formula for a coupled sum

For positive weights $w$ on the support $A$ put $g(s)=\max_{x+y=s}\sqrt{w(x)w(y)}$. Then

$$
 H_*(P)=\inf_{w>0}\left(\log\sum_{s\in A+A}g(s)-\sum_{x\in A}P(x)\log w(x)\right). \tag{3}
$$

For any coupling, the Gibbs inequality comparing its sum law to the distribution proportional to $g$ gives the upper bound in (3). Conversely choose a maximizing coupling with sum law $R$. Every possible sum has positive $R$-mass: mixing in a small amount of the independent coupling would otherwise increase entropy by a term of order $-\epsilon\log\epsilon$ at the missing sums, with at most an $O(\epsilon)$ loss elsewhere. Differentiating entropy toward any other feasible coupling shows that the maximizing coupling minimizes the expected cost $\log R(x+y)$ at the given marginals. Finite transportation linear programming duality gives potentials $u,v$ with $u(x)+v(y)\le\log R(x+y)$ and $\mathbb E_P(u+v)=-H_*(P)$. Interchanging $x,y$ and averaging yields $\sqrt{w(x)w(y)}\le R(x+y)$ for $w=\exp(u+v)$. These weights attain (3).

The maximum need not equal $\log|A+A|$. For the three-term-free set $A=\{0,1,3,4,20\}$ a uniform distribution on its 14 sums would require at least $6/14$ occurrences of the entry 20 per pair on average. Two uniform marginals provide only $2/5$.

## Integrating the size of a sumset

Suppose $|A|=m$ and $|S+S|\ge D(|S|/m)^2$ for all nonempty $S\subseteq A$. Number the points in decreasing order of $w$. For each threshold $t>0$, the set on which $g\ge t$ contains $S_t+S_t$ where $S_t=\{x:w(x)\ge t\}$. Integration gives

$$
  \sum_s g(s)\ge\frac{D}{m^2}\int_0^\infty |S_t|^2\,dt
       =\frac{D}{m^2}\sum_{j=1}^m(2j-1)w_j.                        \tag{4}
$$

Applying the Gibbs inequality to this weighted sum yields from (3)

$$
 H_*(P)\ge H(P)+\log(D/m)+\sum_{j=1}^m P_j\log((2j-1)/m).
$$

If $\max P_j\le C/m$, the last term is at least $-C$. Indeed $(2j-1)\ge j$ and $\sum_{j=1}^m\log(m/j)\le m$ by integration. This also works when the ordering of the weights differs from that of the probabilities.

For a progression-free $A$, the integer projection theorem gives $|S+S|\ge b_k(|S|)/12$. Placing two copies of any extremizer in $[0,b_k(j))$ and $[2b_k(j),3b_k(j))$ gives $b_k(2j)\le3b_k(j)$. A progression visiting both intervals would have consecutive terms in one interval and a crossing pair, whose step sizes are incompatible. For $1\le j\le m$, iterate $\lceil\log_2(m/j)\rceil$ times. This gives $b_k(j)\ge (b_k(m)/3)(j/m)^{\log_2 3}\ge (b_k(m)/3)(j/m)^2$. Use $D=b_k(m)/36$ and $C=1$ for the lower bound in (1). A set of $n$ points in a shortest interval has at most $2b_k(n)-1$ sums, giving the upper bound.

## Dispersion of the point probabilities

Write $T=H_*(P)-h\ge0$ and bin points by $I=\lfloor-\log P(X)\rfloor$. Write $\pi_i=\Pr(I=i)$, $P_i$ for the conditional law on a nonempty bin, $m_i$ for its support size and $h_i=H(P_i)$. The probabilities within one bin differ by a factor at most $e$, so $0\le\log m_i-h_i\le1$. The projection bound also gives $|S+S|\ge |S|^2/(8r_k(m_i))$ for every subset of this bin. The preceding estimate with $C=e$ implies

$$
 H_*(P_i)\ge h_i+L_{m_i}-O(1).
$$

Couple both draws in the same bin using its maximizing law. Conditional entropy gives

$$
                   T\ge\mathbb E L_{m_I}-H(I)-O(1).                  \tag{5}
$$

The entropy of the bin index can be controlled by $T$ independently of $h$. Take independent bin indices $I,J$ and independent conditional draws in them. Given $I,J$, their sum has entropy at least $\max(h_I,h_J)$ by further conditioning on one summand. Thus $T\ge\frac12\mathbb E|h_I-h_J|-H(I)$, since $\mathbb E h_I=h-H(I)$. Jensen's inequality gives $\mathbb E|h_I-h|\le2T+3H(I)$. Also $h_i=\mathbb E[-\log P(X)\mid I=i]+\log\pi_i$ gives $\mathbb E|I-h_I|\le1+H(I)$. Hence

$$
 \mathbb E|I-h|\le 1+2T+4H(I),\qquad H(I)=O(\log(2+T)).
$$

For the second bound, compare the integer law of $I$ by the Gibbs inequality to weights proportional to $\exp(-|i-\lfloor h\rfloor|/s)$ for $s=2+\mathbb E|I-h|$. Their normalizing sum is $O(s)$ and their mean negative log weight before normalization is $O(1)$. This gives $H(I)\le O(1)+\log(2+T+H(I))$, proving the claim. In particular $\mathbb E|h-\log m_I|=O(1+T)$.

## Comparing the different cardinalities

For positive integers $M\ge m$, the radix product $r_k(2mj)\ge r_k(m)r_k(j)$ and the Rankin–O'Bryant estimate $\log(j/r_k(j))=O_k((1+\log j)^\gamma)$ give

$$
 L_M\le L_m+O_k((1+\log(M/m))^\gamma).
$$

For $M\ge4m$ use $j=\lfloor M/(2m)\rfloor$, and for $M<4m$ use monotonicity of $r_k$. Conversely if $m\ge M$, partition into intervals of length $M$ to get $L_m\ge L_M-\log2$. Apply these bounds to $M=n=\lfloor e^h\rfloor$ and $m=m_I$. Concavity of the $\gamma$ power and the dispersion bound give $\mathbb E L_{m_I}\ge L_n-O_k((1+T)^\gamma)$. Combining with (5) yields $T\ge L_n-O_k((1+T)^\gamma)$. If $T\le L_n$ this implies the required lower bound in (2), and larger values already suffice. The independent-copy claim follows from $H_*(P)-H(P)\le3[H(X+X')-H(P)]$, obtained by adding an independent draw to one member of a coupling and subtracting it from the other. [Radix comparison](sumsets-and-intervals.md#growth-at-the-same-cardinality) · [O'Bryant](https://arxiv.org/abs/0811.3057) · [Coupled and independent sum calculation](cap-sumset-expansion.md#sum-entropy-with-prescribed-marginals)

For the upper bound choose $m=\lceil e^h\rceil\le2n$, so $b_k(m)\le3b_k(n)$. An $m$-point extremizer in its shortest interval supports a law of any entropy up to $\log m$, by continuous interpolation from a point mass to the uniform law. All its sums lie in an interval of length less than $2b_k(m)$. The radix comparison cited above gives $\log(b_k(n)/n)\le L_n+O_k((1+L_n)^\gamma)$, proving (2). Szemerédi's theorem gives $L_n\to\infty$ at fixed $k$, so the relative error in the entropy increase tends to zero. This identifies a quantity with the same leading logarithmic density loss as the interval problem. Its value as a function of $h$ remains unknown.

## Checks

Run `python3 tools/erdos142/check_coupled_sums.py`. It computes the shortest interval for every cardinality occurring in its exhaustive hosts $[0,11)$ and uses all progression-free subsets for $k=3,4,5$. It checks 10,134 weighted examples and 23,533 individual level sets, with seed 142 for the random weights. For 39 product laws on binary digits in base three it constructs both an exact rational maximizing coupling and positive weights attaining the dual bound. Lean verifies the summation-by-parts identity in (4). [Exact checks](../tools/erdos142/check_coupled_sums.py) · [Lean identity](../tools/erdos142/CoupledSums.lean)
