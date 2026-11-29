# Keeping the alternating term in the last Rankin shell

The alternating term can also pass to the next shell. This improves the sixteen-term coefficient further to $6.5675852121$. [Two-stage transfer](parity-stage-transfer.md)

For the ordinary integer extremum, with natural logarithms and $n=\lceil\log_2 k\rceil$, the bound

$$
r_k(N)\gg_k N(\log N)^{1/(2n)}\exp[-C_k(\log N)^{1/n}]
$$

holds with the following smaller coefficients. At eight terms the gain comes from an interval of width $1/3$ for modular quadratics. At fourteen through sixteen terms an interval of width $1/10$ works for modular quartics.

| $k$ | Earlier coefficient | New coefficient, rounded |
| --- | ---: | ---: |
| 8 | 4.01218047 | 3.74261687 |
| 14, 15, 16 | 7.29806222 | 6.96690872 |

A modular polynomial in these intervals can have an alternating component. Combining consecutive differences cancels its contribution to the squared height. The matching upper estimate for $r_k$ remains open. [Previous finite-length bounds](short-polynomial-lifts.md) · [Rankin transfer](polynomial-circle-lifts.md#transferring-a-polynomial-lift-to-integer-sets)

## An interval test for the last stage

Write $S$ for the forward shift and $\Delta=S-1$. Fix $D\ge1$ with $k\ge2D+1$. For each $1\le e\le D$ choose $0\le t_e\le e$. A positive $t_e$ requires $k\ge3e+t_e+1$. For a polynomial in $S$ let $\|\cdot\|_1$ denote the sum of absolute values of its coefficients. Then

$$
 s=\frac{2}{\max_{1\le e\le D}\|\Delta^{e+1}(S+1)^{t_e}\|_1}
$$

can replace the measure of a degree-$D$ lift **in the last shell** of the construction.

Suppose $P$ has degree $e\ge1$ and its first $k$ values modulo one lie in $(0,s)$. Write $u_j=\{P(j)\}$ and $t=t_e$. Every applicable translate of $\Delta^{e+1}(S+1)^tu$ has integer value, since this operator annihilates $P$. Its coefficients sum to zero, and the positive coefficients sum to half their total absolute value. The open interval therefore bounds the absolute value of the integer strictly below one. Thus $u$ satisfies the recurrence with characteristic polynomial $(z-1)^{e+1}(z+1)^t$.

On these $k$ indices this gives

$$
u_j=Q(j)+(-1)^jR(j),\qquad \deg Q\le e,\qquad \deg R<t .
$$

Take $R=0$ at $t=0$. The displayed sequences solve the recurrence. Their two polynomial spaces are independent because $(S+1)^t$ kills the alternating summand and multiplies the leading coefficient of any ordinary polynomial by $2^t$. A linear combination vanishing at the first $e+t+1$ indices extends as zero by the monic recurrence. Hence independence also holds on this initial interval. The family has exactly $e+t+1$ dimensions, enough to match the initial values of every solution.

Set $V=\Delta^e Q(0)$ and let $v=e+t$ for $t>0$, or $v=0$ for $t=0$. On the available indices we have

$$
 (S+1)^t\Delta^e u(0)=2^t V,\qquad
 (S+1)^v\Delta^{2e}(u^2)(0)=2^v\binom{2e}{e}V^2.                 \tag{1}
$$

For the second identity the ordinary polynomial $Q^2+R^2$ has order-$2e$ difference $\binom{2e}{e}V^2$, since $\deg R<e$. The other term is $2(-1)^j Q(j)R(j)$ and its polynomial factor has degree at most $e+t-1$. It is killed by $(S+1)^v$. The first identity also gives $2^t V\equiv 2^t\Delta^eP(0)\pmod1$.

## Projection to integers

Let $r_{k,D}(M)$ be the maximum size of a subset of $[1,M]$ containing no length-$k$ sequence of values of a nonconstant polynomial of degree at most $D$. For fixed $k,D$ the interval test gives

$$
 r_{k,D}(M)\gg_{k,D} M(\log M)^{1/4}
     \exp[-2\sqrt{2\log(1/s)\log M}].                              \tag{2}
$$

Take the box $(0,s)^d$ in the torus with height $H(x)=\sum_i x_i^2$ of its ordinary representatives. Its conditional variance is at most $d$. Partitioning a central interval of length $4\sqrt d$ gives a shell of width $\eta$ with ambient measure $\gg s^d\min(1,\eta/\sqrt d)$. Put $\eta=c_{k,D}dM^{-2/d}$ for a sufficiently small positive constant.

Suppose the first $k$ values of a polynomial $P$ of actual degree $e\le D$ are integers in $[1,M]$ and the points $w+P(j)\theta$ all hit this shell. Apply (1) coordinate by coordinate. The normalized square contrast $2^{-v}(S+1)^v\Delta^{2e}$ has coefficient norm at most $2^{2e}$ and coefficient sum zero. This gives $\sum_i V_i^2\ll_D\eta$. Also $2^tV_i\equiv 2^tA\theta_i\pmod1$ with $A=\Delta^e P(0)$ a nonzero integer of absolute value at most $2^D M$. For uniform $\theta$, the vector $2^tA\theta$ is uniform at each fixed $e,A$. The torus ball of radius $C_D\sqrt\eta$ has measure at most $(2\pi{\rm e}C_D^2\eta/d)^{d/2}$. A union bound over at most $D2^DM$ degrees and absolute differences is strictly below one with our choice of $c_{k,D}$, uniformly in $d$. Fix a direction avoiding the balls and average $w$ to keep at least $M$ times the shell measure. Taking $d$ nearest to $\sqrt{2\log M/\log(1/s)}$ proves (2).

For $D=2^{n-2}$ use (2) at the last stage and ordinary lifts of costs $a_j$ at the earlier degrees $j=1,2,4,\ldots,D/2$. The resulting coefficient is $n(2^{n-1}\log(1/s)\prod_j a_j)^{1/n}$. At eight terms the outer measure is $9/14$ and the exact coefficient is $3(4\log(14/9)\log 3)^{1/3}$. At fourteen through sixteen terms the outer measures are $2/3$ and $7/24$, giving $4(8\log(3/2)\log(24/7)\log10)^{1/4}$. In both calculations one can use $t_D=1$ and $t_e=0$ for $e<D$. [Outer circle measures](long-torus-lower-bound.md) · [Quadratic measure at fourteen terms](short-polynomial-lifts.md#four-certified-quadratic-domains)

## Higher degree

At $k\ge3D+\lfloor(D+1)/3\rfloor+1$ take $t_e=\lfloor(e+1)/3\rfloor$. The interval satisfies

$$
 \log(1/s)\le (D/2)\log 3+O(\log(2D)).
$$

Indeed $\sup_{|z|=1}|(z-1)^3(z+1)|=3\sqrt3$, by maximizing $16|\sin^3 x\cos x|$. Write $e+1=3t_e+r$ with $0\le r\le2$. The supremum of the stencil on the unit circle is at most $(3\sqrt3)^{t_e}2^r\ll(\sqrt3)^{e+1}$. Cauchy–Schwarz and Parseval bound its coefficient norm by this supremum times $\sqrt{e+t_e+2}$. The classical last interval costs $D\log 2$. For $D=8$ the exact widths from the test are $1/126$ at $k=26$, $1/96$ at $k=27$, and $1/84$ at $28\le k\le32$. The classical width is $1/256$.

## Checks

Lean 4.33.1 verified the eight- and fourteen-value square identities directly from consecutive recurrences, and verified the quadratic interval estimate. Its axiom reports list only propositional extensionality, classical choice and quotient soundness. Run `lake env lean -DwarningAsError=true /path/to/ParityShell.lean` inside the pinned formal-conjectures checkout. The general recurrence decomposition, product projection and dimension optimization are the arguments above. [Lean declarations](../tools/erdos142/ParityShell.lean)

Run `python3 tools/erdos142/check_parity_shell.py` from this checkout. The integer test checks 630 polynomial pairs through degree twelve, all 3684 modular quadratic words in the width-$1/3$ arc at moduli 2 through 65, and the seven quartic words in the width-$1/10$ arc at moduli 11 through 17. Among the quadratics, 140 had a nonzero ordinary third difference. A separate 36 deliberately nonordinary quadratic and quartic examples test zero and nonzero surviving coefficients. The checker also computes the displayed widths and constants. [Reproducible verifier](../tools/erdos142/check_parity_shell.py)
