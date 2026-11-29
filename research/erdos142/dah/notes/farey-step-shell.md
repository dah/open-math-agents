# An interval construction using rational steps

Fix $Q\ge1$ and put $M_Q=\sum_{q=1}^Q\varphi(q)$ with $\varphi(1)=1$. On the circle use the single open interval $T=(0,Q/(Q+1))$. The least length at which a nonzero fixed linear combination of the squared representatives, with coefficients summing to zero, can be nonnegative on every progression in $T$ is exactly

$$
 K_Q=1+2M_Q .
$$

At this length the combination measures the square of the distance of the step to a rational with denominator at most $Q$. This gives a lower bound for integer sets avoiding long progressions with explicit dependence on $k$ and $N$. The earlier construction using several circle partitions gives another bound with density loss of order $k^{-1/2}$ in one coordinate. [Earlier circle construction](arbitrary-sets.md#deleting-cells-to-lift-long-progressions)

## The contrast

Among $0,h,\ldots,Qh$ modulo one, two points have a circular gap at most $1/(Q+1)$, by ordering them and summing the $Q+1$ gaps. Thus for some $1\le q\le Q$ and integer $a$, one can write $h=a/q+\sigma$ on the circle with $|q\sigma|\le1/(Q+1)$. Suppose $u_j=\{x+jh\}\in T$ for $0\le j<k$. Then $u_{j+q}-u_j=q\sigma$ wherever both indices occur. The alternative representatives have magnitude at least $Q/(Q+1)$, larger than any difference inside the open interval. It follows that

$$
u_j=j\sigma+c_{j\bmod q},\qquad
u_j^2=j^2\sigma^2+2j\sigma c_{j\bmod q}+c_{j\bmod q}^2 .
$$

Let $S$ denote forward shift, and let $W$ be a real polynomial divisible by $(z^q-1)^2$ for every $1\le q\le Q$. Normalize $W=(z-1)^2 B$ with $B(1)=1$, whenever it has a zero of exactly order two at one. The factor $(S^q-1)^2$ annihilates functions that are affine on each residue class modulo $q$. The second difference of $j^2$ is two, so $W(S)(u^2)(0)=2\sigma^2$ whenever $\deg W<k$. In particular, any two qualifying rationals yield the same squared slope on a surviving word. The polynomial of smallest possible degree with the required divisibilities is a scalar multiple of $\prod_{q=1}^Q\Phi_q(z)^2$, with $\Phi_q$ the cyclotomic polynomial. Its degree is $2M_Q$ and it admits the indicated normalization.

For necessity suppose $W(z)=\sum_{j<k}w_j z^j$ is nonzero, $W(1)=0$, and $\sum_j w_j u_j^2\ge0$ on every such progression. Fix $1\le q\le Q$ and consider step $1/q$ and translates with starting points $x+b/q$, $b=0,\ldots,q-1$, where $0<x<1/q-1/(Q+1)$. All points are interior. Summing the surpluses over the cyclic starts gives zero by $W(1)=0$, so every surplus vanishes throughout this open range of $x$. Differentiation in $x$ shows $\sum_j w_j((b+j)\bmod q)=0$. Subtracting two successive cyclic starts gives $\sum_{j\equiv a\bmod q}w_j=0$ for every $a$.

At each such start the step can also vary on both sides. The derivative of the surplus in the step must vanish at its local minimum, giving $\sum_j j w_j(x+((b+j)\bmod q)/q)=0$. Vary $x$ to obtain $\sum_j j w_j=0$, and again subtract successive starts to obtain $\sum_{j\equiv a\bmod q}j w_j=0$ for every $a$. These two residue-class identities mean $z^q-1$ divides both $W(z)$ and $zW'(z)$. Its roots are nonzero and simple, so $(z^q-1)^2$ divides $W$. This proves the asserted minimum length, including constant-step translates when $q=1$.

## A filter with uniformly bounded coefficients

The minimum-length contrast already gives the shell construction for each fixed $Q$. To control constants uniformly in $Q$, use the following slightly longer one. Write $[r](z)=1+\cdots+z^{r-1}$. For each integer $Q/2<r\le Q$ take $[r](z)$, except that for $r=2s$ with $3s\le Q$ take $1+z^s$. Let $A$ be the product of these factors, divided by its value at one. Every $[q]$ for $q\le Q$ divides this product over the reals. Before shortening, every $q$ has a multiple in $(Q/2,Q]$. Each shortened $[2s]=[s](1+z^s)$ has its missing roots supplied by the unshortened factor $[3s]$, since $3s>3Q/4$. The factors $[s]$ and $1+z^s$ have disjoint roots. Thus $W=(z-1)^2 A^2$ has all the required double roots. Its coefficient norm is at most four because $A$ has nonnegative coefficients summing to one.

This contrast works at every $k\ge 2\deg A+3$. In particular the latter length is
$$
 3+2\sum_{Q/2<r\le Q}(r-1)-
   2\sum_{Q/4<s\le Q/3}(s-1)
 =\frac{101}{144}Q^2+O(Q).
$$
For comparison, the exact minimum length is $(6/\pi^2+o(1))Q^2$. There are $2M_Q-1$ ordered coprime pairs in $[1,Q]^2$ by reflection in the diagonal. Möbius inversion counts the same pairs as $\sum_{a\le Q}\mu(a)\lfloor Q/a\rfloor^2=Q^2/\zeta(2)+O(Q\log(2Q))$, giving the estimate.

## Uniform lower bound for the integer problem

For any $N$ distinct integers, any $d\ge1$ and any $k\ge2\deg A+3$, the host has a $k$-term-free subset of size at least
$$
 cN\left(\frac Q{Q+1}\right)^d
       \min\!\left(1,\frac{\sqrt d}{M_Q^2}N^{-2/d}\right) .              \tag{1}
$$
Here $c>0$ is absolute. This applies in particular to $r_k(N)$.

On $T^d$ the height $H=\sum_i u_i^2$ has conditional variance at most $d$. A shell of width $\delta^2$ therefore has ambient measure at least a constant times $(Q/(Q+1))^d\min(1,\delta^2/\sqrt d)$. This follows by dividing an interval of length $4\sqrt d$ containing three quarters of the conditional mass into equal or shorter bins. For any progression in the shell, apply the same normalized contrast $W$ to every coordinate and sum. Its coefficient sum is zero and its norm is at most four. Thus $2\sum_i\sigma_i^2\le2\delta^2$. Its step is in a torus ball of radius $\delta$ about one of at most $M_Q^d$ vectors of reduced rational residues.

Map the host into the torus by $x\mapsto w+x\theta$ with independent uniform $w,\theta$. For a fixed increasing progression its starting image is uniform independently of its step, and its step is also uniform. The probability that it survives is at most the shell measure times $M_Q^d(2\pi{\rm e}/d)^{d/2}\delta^d$, using the Euclidean unit-ball volume bound. Put $\delta=\sqrt d\,N^{-1/d}/(8M_Q)$. This probability is at most the shell measure divided by $N$. The number of increasing progressions is at most $\binom N2$, since their first two terms determine them. Deleting a vertex from each surviving progression costs in expectation at most half the expected number of hits. This proves (1).

In particular there are absolute $c,C>0$ such that for all $k\ge3,N\ge1$ the host has a $k$-term-free subset of size at least
$$
 cN\, k^{-15/8}(\log(2N))^{1/4}
       \exp[-C k^{-1/4}\sqrt{\log(2N)}].
$$
For detail take $Q=\lfloor\sqrt{k-2}\rfloor$, which is admissible since $2\deg A+3\le Q^2+2$ and satisfies $Q\asymp\sqrt k$. Put $a=\log(1+1/Q)$, $L=\log(2N)$, $t=\sqrt{2L/a}$ and $d=\lceil t\rceil$. Then $ad+2\log(N)/d\le2\sqrt{2aL}+a$. The second argument of the minimum in (1) is bounded above by an absolute constant. Indeed $t\le d\le2t$, and $\sqrt d\,N^{-2/d}\ll\sqrt t\,e^{-at/2}\ll a^{-1/2}$, whereas $M_Q\ge Q$. Thus (1) bounds the size below by $cN a^{-1/4}L^{1/4}M_Q^{-2}\exp[-2\sqrt{2aL}]$. Use $a\asymp1/Q$ and $M_Q\le Q^2$. For fixed $k$ the earlier multistage Rankin construction has a smaller power of $\log N$ once $k\ge5$. [Multistage estimates](prime-polynomial-lifts.md)

## Reproduction

Run `python3 tools/erdos142/check_farey_shell.py`. It checks all 8436 residue-class moment pairs in each of the minimum-length and bounded-coefficient filter families for $1\le Q\le36$. It also tests every start and step of cyclic grids of orders 2 through 82 for $1\le Q\le7$, checking the identity for every qualifying rational on all 109415 surviving progressions, including 77006 with nonzero slope. The proof of uniformity and the sharp length are given above. [Integer verifier](../tools/erdos142/check_farey_shell.py)
