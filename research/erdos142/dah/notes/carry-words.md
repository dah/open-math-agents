# How many digit-carry patterns two integer sets must realize

Fix a base $q\ge2$. For $A,B\subseteq\{0,\ldots,q^d-1\}$ let $\mathcal C_q(A,B)$ be the set of length-$d$ binary words obtained by recording every outgoing carry when adding $a\in A$ to $b\in B$ from least to most significant digit. The incoming carry in the first column is zero. Put

$$
 R_q=\left\lfloor\frac{(q+1)^2}{4}\right\rfloor,\qquad
 \theta_q=\frac{\log 2}{\log(q^2/R_q)} .
$$

For all nonempty $A,B$,

$$
 |\mathcal C_q(A,B)|\ \ge\
 2^d\left(\frac{|A||B|}{q^{2d}}\right)^{\theta_q}.                 \tag{1}
$$

The exponent is best possible for each base. In particular any two extremal sets for $r_k(q^d)$ realize at least $2^d\exp[-O_{q,k}(d^{1/\lceil\log_2 k\rceil})]$ distinct carry words. This uses the ordinary integer lower bound of O'Bryant and translation between the intervals $[1,q^d]$ and $[0,q^d)$. Here an extremal set is written in the latter interval before addition. The conclusion applies to two different extremizers. [O'Bryant's lower bound](https://arxiv.org/abs/0811.3057)

## An entropy inequality for a two-color table

Color each entry of a finite rectangular table zero or one. Fix positive reference probabilities $P_0,Q_0$ on its rows and columns. Suppose the largest reference mass $P_0(S)Q_0(T)$ of any monochromatic rectangle $S\times T$ is $r\le1/2$. Write $\theta=\log 2/\log(1/r)\le1$ and use natural logarithms. For any two marginal laws $P,Q$ there is a joint law with these marginals whose output color $J$ satisfies

$$
 \log2-H(J)\le\theta\big(D(P\Vert P_0)+D(Q\Vert Q_0)\big).          \tag{2}
$$

To see this, the feasible probabilities of color one form a closed interval by convexity and compactness. If it contains $1/2$, choose the fair law. Otherwise one color has probability strictly above $1/2$ in every coupling. Its minimum probability is the maximum of zero and $P(S)+Q(T)-1$ over monochromatic rectangles in that color. Indeed, route the two marginals through edges of the other color using a flow network. For any row set $S$ its neighbor set in the other color is $N(S)$, and its mass deficiency is $P(S)-Q(N(S))$. The maximum deficiency equals the mass left over by a maximum flow. The remaining two marginals can be matched arbitrarily, since a positive pair of unmatched marginals connected by an edge of the other color would augment the flow. Taking $T$ to be the complement of $N(S)$ gives the claimed minimum. For a threshold on the sum this is the discrete fixed-marginal sum bound. [Makarov's theorem](https://doi.org/10.1137/1126086)

Choose a rectangle attaining the minimum probability $s>1/2$. Set $a=P(S)$, $b=Q(T)$, $u=P_0(S)$, $v=Q_0(T)$, so $a+b=1+s$ and $uv\le r$. Grouping the terms of relative entropy according to membership gives

$$
 D(P\Vert P_0)+D(Q\Vert Q_0)\ge D(a\Vert u)+D(b\Vert v),
$$

where $D(x\Vert y)$ now denotes binary relative entropy. Define $g(s)$ as the minimum of the right side under $a+b=1+s$. When $0<u,v<1$, the two minimizing probabilities have the same log-odds tilt from their respective reference probabilities. More explicitly, their odds are $e^\lambda u/(1-u)$ and $e^\lambda v/(1-v)$. Differentiating $a+b=1+s$ with respect to $\lambda$ gives $ds/d\lambda=a(1-a)+b(1-b)$. The first derivative of $g$ is $\lambda$, by the constraint and the equality of the two first derivatives of binary relative entropy. Hence

$$
 g''(s)=\frac{1}{a(1-a)+b(1-b)}\le\frac{1}{s(1-s)}.
$$

The difference of the two variance denominators is $a(1-a)+b(1-b)-s(1-s)=2(1-a)(1-b)\ge0$. If one of $u,v$ equals one, its corresponding probability equals one and $g''(s)=1/[s(1-s)]$ directly. A zero reference mass cannot force $s>1/2$. It follows that $\theta g(s)-D(s\Vert1/2)$ is concave on $[1/2,1]$, using continuity at the ends. At $1/2$ it is nonnegative. At one it is $\theta\log(1/(uv))-\log2\ge0$. This proves (2) by taking the minimizing coupling. A maximum reference rectangle, with both reference laws conditioned on its sides, shows the coefficient in (2) is sharp.

## Addition from the least significant digit

With incoming carry $c\in\{0,1\}$, the table of outgoing carries has entries $\lfloor(i+j+c)/q\rfloor$ for $0\le i,j<q$. On a zero rectangle the largest row and column labels sum to at most $q-1-c$. If its sides have sizes $a,b$, this gives $a+b\le q+1-c$. On a one rectangle reflect both digit labels about $(q-1)/2$ to obtain $a+b\le q+c$. The largest product for either color and either input carry is at most $R_q$, attained on a zero rectangle for $c=0$. Use uniform reference laws in (2).

In fact, take any two laws on the $d$-digit integers. Couple them one digit at a time. Given both prefixes, use (2) on the current carry table with each next digit marginal conditioned on its own prefix. The construction keeps the prescribed marginal laws. Both prefixes determine all earlier carries, so the conditional entropy of the next carry given those carries is at least its conditional entropy given the two prefixes. Summing and using the entropy chain rule gives a coupling with

$$
 H(C_1,\ldots,C_d)\ \ge\
 d\log2-\theta_q\,[2d\log q-H(X)-H(Y)].
$$

Uniform marginal laws on $A,B$ give (1), since entropy is at most the logarithm of support size. In base two this specializes to $|\mathcal C_2(A,B)|\ge |A||B|/2^d$.

## Sharpness with and without progressions

Take integers $u+v=q+1$ with $uv=R_q$. Restrict each of the lowest $j$ digits of $A$ to $[0,u)$ and of $B$ to $[0,v)$. Leave the other $d-j$ digits unrestricted. The lowest $j$ columns never carry. Each higher column can produce the desired carry by taking both digits zero or both $q-1$. Thus there are exactly $2^{d-j}$ carry words and $|A||B|=R_q^j q^{2(d-j)}$. Equality in (1) holds for every $0\le j\le d$.

Even when the two integer sets must be three-term-free, these examples attain the same exponential rates in $d$. For any host $S\subset[0,q^d)$ and any extremal three-term-free $T$ in that interval, average $|S\cap(T+t)|$ over the $2q^d-1$ possible differences. Some translate retains at least $|S|\,r_3(q^d)/(2q^d-1)$ points. Apply this separately to the two digit hosts. Their carry count can only decrease, and Behrend's lower bound makes the loss in each log-cardinality $O_q(\sqrt d)$. For odd $q$ the two hosts may coincide and the same subset can be used on both sides. Inequality (1) limits constructions that restrict possible carry patterns. The asymptotic equivalent for the integer extremal function remains open.

## Checks

Run `python3 tools/erdos142/check_carry_words.py`. It verifies (1) on all 172,200 pairs up to exchange of nonempty subsets in the listed binary, ternary and one-digit hosts. It uses integer powers for the equality cases and rational intervals for other logarithms. With seed 142, it compares 320 exact transportation extrema obtained by permuting labeled unit masses against exhaustive monochromatic-rectangle deficiencies. It also checks 52 largest rectangle sizes in bases 2 through 14. Lean verifies the variance comparison and the arithmetic rectangle bound used in the proof. [Integer and rational checks](../tools/erdos142/check_carry_words.py) · [Lean lemmas](../tools/erdos142/CarryWords.lean)
