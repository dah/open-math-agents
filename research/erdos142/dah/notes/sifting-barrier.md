# The fourth power of log density in the sifting step

For a set $E$ in a finite group write $\alpha_E=|E|/|G|$, $\ell_E=\log(2/\alpha_E)$ and $\mu_E=1_E/\alpha_E$. Use normalized expectations, $C_E(h)=\mathbb E_x\mu_E(x)\mu_E(x+h)$ and $\Lambda(f)=\mathbb E_{x,d}f(x)f(x+d)f(x+2d)$.

There are prime cyclic groups and sets $A$ in them with $\ell_A\asymp L\to\infty$ such that

1. $\Lambda(\mu_A)\to e^{-2}$.
2. For every fixed $\tau>0$, $\|C_A\|_{\lfloor\tau L\rfloor}\to e^{2\tau}$.
3. For each fixed $\epsilon>0$, any nonempty $X,Y\subseteq G$ satisfying $\mathbb E_{x\in X,y\in Y} C_A(x-y)\ge1+\epsilon$ must have $\ell_X\ell_Y\gg_\epsilon L^4$.

The same cost $\gg L^4$ holds if a fixed positive fraction of $X\times Y$ has $C_A(x-y)\ge1+\epsilon$. The constants in this version may also depend on that fraction. Thus one cannot improve the order of the product of the two logarithmic density losses by changing the sifted sets alone, even with a constant deficit in the normalized three-term count. In Raghavan's proof, the two sifted log densities are $O(\ell_A^2)$ and their product enters almost-periodicity. Our example has many progressions. Recovering information peculiar to progression-free sets, finding structure directly, or improving the later almost-periodicity argument could still improve the upper bound. [Raghavan, Lemma 3.3 and Theorem 3.4](https://arxiv.org/html/2603.27045v3#S3) · [Bloom and Sisask on the Kelley–Meka sifting step](https://msp.org/ent/2023/2-1/ent-v2-n1-p02-p.pdf)

## A prime cyclic example

Take large integer $L$, $n=L^3$, $b=L^2$, $a=1/L$ and a prime $2b^n<P<4b^n$. Use $G=\mathbb Z/P$. Let $u_i(x)=2\pi b^i x/P$ for $0\le i<n$ and define
$$
 g(x)=\prod_i[1+a(2\cos u_i(x)-2\cos(2u_i(x)))],
 \qquad \psi(u)=2\cos u+2\cos(2u).
$$
Every factor is positive. A relation $\sum_i c_i b^i=0\pmod P$ with $|c_i|<b/2$ is an integer equality by the bound on $P$ and then all $c_i$ vanish by successive reduction modulo $b$. Consequently expectations of products of coordinate trigonometric polynomials of degrees $<b/2$ factor into the corresponding constant terms.

In particular $\mathbb E g=1$. Its normalized autocorrelation before rounding is exactly
$$
 R(h)=\mathbb E_xg(x)g(x+h)=\prod_i[1+a^2\psi(u_i(h))].
$$
The one-coordinate Fourier coefficients of $g$ are $1,a,a,-a,-a$ at frequencies $0,1,-1,2,-2$. In the identity $\Lambda(g)=\sum_\xi\widehat g(\xi)^2\widehat g(-2\xi)$, the multiplier $-2$ must match digit by digit by the same absence of short relations. The one-coordinate sum is $1-2a^3$. Hence $\Lambda(g)=(1-2a^3)^n\to e^{-2}$. Changing the minus sign in $g$ to a plus preserves $R$ and replaces this limit by $e^2$.

For $q=\lfloor\tau L\rfloor$, expand $R^q$. Since $2q<b/2$, the constant term is the $n$th power of the one-coordinate integral. The mean of $\psi$ on a circle is zero and its second moment is four. The absolute tail of the binomial expansion after order two is $O((qa^2)^3)$, since $|\psi|\le4$ and $qa^2\to0$. Thus
$$
 \log\|R\|_q=\frac nq\log\big[1+2q(q-1)a^4+O((qa^2)^3)\big]
 =2\tau+o(1).
$$

## Replacing the weight by an ordinary set

Let $M=e^{1000L}$, $u=\min(g,M)$ and $\alpha_0=M^{-1}$. For each integer $1\le j\le6$ we have $\mathbb E g^j\le e^{8j^2L}$. Indeed factor the expectation into one-coordinate integrals, use $1+t\le e^t$, and apply the bounded centered exponential-moment inequality to a real variable of range at most eight. It follows that $\|g-u\|_3^3\le M^{-3}\mathbb E g^6$. Hölder and telescoping the products show that replacing $g$ by $u$ changes its mean, every autocorrelation and its progression count by $O(e^{-800L})$. All the coordinate marginals in these averages are uniform.

Independently include each $x$ with probability $\alpha_0u(x)$. Put $f=1_A/\alpha_0$. The expected mean of $f$ is $\mathbb E u$, and the expected autocorrelation at every nonzero shift is the autocorrelation of $u$. In the progression count only $d=0$ repeats a point. Its contribution to the discrepancy in expectation from $\Lambda(u)$ is $O((M^2+\mathbb E u^3)/P)$. Changing the membership of one point changes the mean by at most $M/P$, a two-point count by $2M^2/P$ and the progression count by $3M^3/P$. The bounded-differences inequality and a union bound give a simultaneous error $\le e^{-200L}$ from all these expectations with positive probability, since $P\exp[-cP e^{-6400L}]\to0$.

Fix such an outcome and normalize by the actual density. We have $\alpha_A=\alpha_0(1+O(e^{-200L}))$, $\Lambda(\mu_A)=e^{-2}+o(1)$ and $C_A(h)=R(h)+O(e^{-190L})$ uniformly for $h\ne0$, using $R\le e^{4L}$. At zero $C_A(0)=1/\alpha_A$. Its contribution to the $L^q$ norm of the error is at most $(1/\alpha_A+e^{4L})P^{-1/q}=o(1)$ when $q=\lfloor\tau L\rfloor$. This proves the first two claims.

## Concentration on products of arbitrary sets

Write $H(x-y)=\sum_i\psi(u_i(x-y))$, so $R(x-y)\le\exp(H(x-y)/L^2)$. For independent uniform $x\in X,y\in Y$ and $s>0$, we claim that with probability at least $1-3e^{-s}$,
$$
 H(x-y)\le C\sqrt{(\ell_X+s)(\ell_Y+s)}+C\sqrt{ns}+12\pi n/b. \tag{1}
$$
This bound uses the digits of $x/P,y/P$ in base $b$. Their first $n$ digits determine an interval of length $b^{-n}$, which contains at most $P/b^n+1$ possible points of the prime grid. The density of the law of the digits of $x$ relative to uniform product digits is therefore everywhere at most $2/\alpha_X$. Replacing the phase $u_i(x)/(2\pi)$ by the digit at that position divided by $b$ incurs an error less than $1/b$ modulo one. The error in the difference of the phases is less than $1/b$ as well, since both rounding errors are in $[0,1/b)$. The derivative bound for $\psi(2\pi t)$ gives the last term of (1).

Consider any digit law $Q$ with density bounded by $e^t$ relative to product-uniform digits. Given the past, let $Q_i$ be its next-coordinate law, let $U$ be a uniform digit, and set $J_i=1-\sum_d\sqrt{Q_i(d)U(d)}$. Under $Q$ the successive factors
$$
 \frac{\sqrt{U(D_i)/Q_i(D_i)}}{1-J_i}
$$
have conditional mean one. Their product has mean one and is at least $\exp(-t/2+\sum_i J_i)$ by the joint density bound. Markov's inequality gives $\sum_iJ_i\le t/2+s$ except on probability $e^{-s}$. Cauchy–Schwarz gives $\|Q_i-U\|_1\le\sqrt{8J_i}$ by writing each difference as a difference of square roots times their sum.

Condition on the past of both independent digit sequences. Each of the two nonconstant characters in $\psi$ has mean zero under uniform digits. Its conditional means on $X$ and $Y$ therefore have moduli at most $\sqrt{8J_i^X}$ and $\sqrt{8J_i^Y}$. The conditional mean of the $i$th score is at most $32\sqrt{J_i^X J_i^Y}$. Sum and apply Cauchy–Schwarz and the two preceding probability bounds. The sum of the centered score increments is a martingale with increments of absolute value at most eight, so Azuma's inequality bounds its upper tail by $e^{-s}$ at $8\sqrt{2ns}$. This proves (1).

To pass from the tail to the mean, use
$$
 \sqrt{(u+s)(v+s)}\le\sqrt{uv}+(\sqrt u+\sqrt v)\sqrt s+s .
$$
All $\ell_X,\ell_Y$ are $O(L^3\log L)$ since $P<4b^n$. Thus (1), divided by $L^2$, bounds $H/L^2$ in stochastic order by
$$
 C\sqrt{\ell_X\ell_Y}/L^2 + O(1/L)
 + O\!\left(\sqrt{\log L/L}\right)\sqrt W + O(W/L^2),
$$
where $W=\log 3+Z$ and $Z$ has the exponential distribution of mean one. The exponential moment of the two terms involving $W$ tends to one by dominated convergence, uniformly in $X,Y$. We obtain
$$
 \mathbb E_{X,Y} R(x-y)\le (1+o(1))\exp(C\sqrt{\ell_X\ell_Y}/L^2).
$$
If $\ell_X\ell_Y\le L^4$, at least one of $X,Y$ has size $\ge P e^{-L^2}$, so the extra mass of $C_A$ at zero contributes at most $O(Me^{L^2}/P)=o(1)$ to the mean. Taking a suitably small constant in $\ell_X\ell_Y\le c_\epsilon L^4$ now contradicts a mean $\ge1+\epsilon$. For the level-set version use (1) with sufficiently large fixed $s$ and the same negligible diagonal probability. This completes the proof.

Run `python3 tools/erdos142/check_sifting_barrier.py` to check the exact Fourier coefficients, progression counts and selected integral moments in finite prime groups, and every digit cell for the first three test groups. The asymptotic concentration and rounding are proved above. [Exact checker](../tools/erdos142/check_sifting_barrier.py)
