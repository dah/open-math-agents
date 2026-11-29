# Passing an alternating term between Rankin shells

For sixteen-term arithmetic progressions,
$$
 r_{16}(N)\gg N(\log N)^{1/8}
 \exp\!\left[-4\bigl(8\log(24/17)\log3\log11\bigr)^{1/4}(\log N)^{1/4}\right].
$$
The coefficient is $6.5675852121$ to ten decimal places. It comes from a linear circle domain of measure $17/24$, a quadratic interval of measure $1/3$, and a quartic interval of measure $1/11$. The quadratic interval introduces an alternating term. The quartic shell can accept the resulting alternating quadratic in its input. [Linear domain and certificate](asymmetric-linear-charts.md) · [Previous terminal-shell method](parity-terminal-shell.md)

## The forbidden sequence at an intermediate stage

Write $S f(j)=f(j+1)$ and $\Delta=S-1$. For $0\le t\le D$ put $R_{k,D,t}(N)$ equal to the largest size of $A\subset[1,N]$ avoiding every sequence
$$
 P(j)=P_0(j)+(-1)^jP_1(j),\qquad 0\le j<k,
 \quad \deg P_0=D,\quad \deg P_1<t
$$
with all its values in $A$. Coefficients are real. Use $P_1=0$ when $t=0$. Only the ordinary part must have **exact** degree $D$. In particular $R_{k,1,0}=r_k$, by reversal.

Choose $t\le t'\le D$, put $v=D+t'$ when $t'>0$, and $v=0$ otherwise. Suppose $k\ge2D+v+1$. With
$$
 s=\frac{2}{\|\Delta^{D+1}(S+1)^{t'}\|_1},\quad
 m=\lceil K N^{2/d}/\sqrt d\rceil
$$
there are constants $c,K>0$ depending only on the fixed degrees and length for which
$$
 \frac{R_{k,D,t}(N)}{N}\ \ge\
 c\,s^d\,\frac{R_{k,2D,v}(m)}m                                      \tag{1}
$$
for every integer $d,N\ge1$. Here the norm sums the absolute values of the stencil coefficients. The same estimate at $t=t'=0$ admits a previously certified ordinary degree-$D$ circle lift of measure $s$, with its fixed step multiplier. [Ordinary shell transfer](polynomial-circle-lifts.md#transferring-a-polynomial-lift-to-integer-sets)

Take a forbidden input with integer values between 1 and $N$. On the torus consider $w+P(j)\theta$, and suppose all $k$ points lie in $(0,s)^d$. In coordinate $i$ write $u_{i,j}=\{w_i+P(j)\theta_i\}$. Every consecutive value of $\Delta^{D+1}(S+1)^{t'}u_i$ is an integer. Since the coefficients sum to zero, the positive and negative coefficient masses both equal half the norm. The open interval makes this integer strictly smaller than one in absolute value. It vanishes. The recurrence, or interpolation when the number of values equals the order, now gives
$$
 u_{i,j}=Q_i(j)+(-1)^jU_i(j),\qquad \deg Q_i\le D,\quad \deg U_i<t'.
$$
Indeed these sequences solve the monic recurrence, have independent ordinary and alternating components, and span its space of initial values. Denote $V_i=\Delta^D Q_i(0)$. The integer
$$
 A=(S+1)^{t'}\Delta^DP(0)=2^{t'}\Delta^DP_0(0)
$$
is nonzero and has magnitude at most $2^{D+t'}N$. Applying the same stencil to the coordinate representatives gives $2^{t'}V_i\equiv A\theta_i\bmod1$.

The square height $H_j=\sum_i u_{i,j}^2$ has ordinary degree at most $2D$ and alternating degree less than $v$. Its ordinary part is $\sum_i(Q_i^2+U_i^2)$. Since $\deg U_i<D$, its top difference is $\binom{2D}D\sum_i V_i^2$. The remaining part $2(-1)^j\sum_i Q_iU_i$ is killed by $(S+1)^v$. Hence
$$
 (S+1)^v\Delta^{2D}H(0)=2^v\binom{2D}D\sum_i V_i^2.                 \tag{2}
$$

Choose $B\subset[1,m]$ attaining $R_{k,2D,v}(m)$. Set $\tau=\sqrt d/m$ and fix $0<\epsilon<2^{-(2D+v+2)}$. Within $(0,s)^d$ keep shells whose heights are in $z+\tau(B+(-\epsilon,\epsilon))$. Conditional on the box, the height has variance at most $d$. A central interval of length $4\sqrt d$ carries at least three quarters of its mass. If its left endpoint is $a$, average $z$ over $[a-2\sqrt d,a+5\sqrt d]$. Each height in the central interval is captured on $2\epsilon\tau|B|$ of offset length. Thus some choice has ambient measure $\gg s^d |B|/m$.

For any input whose points all hit those shells, write $H_j=z+\tau(b_j+e_j)$, with $b_j\in B,\ |e_j|<\epsilon$. Each applicable value of $\Delta^{2D+1}(S+1)^v b$ is an integer of magnitude $<2^{2D+1+v}\epsilon<1$. It vanishes. If $k=2D+v+1$ no recurrence equations are needed, since interpolation already gives the requisite representation on $k$ values. Thus $b_j$ has ordinary degree at most $2D$ and alternating degree less than $v$. Its ordinary degree must be strictly less than $2D$ by the defining property of $B$. This conclusion allows nonconstant labels of lower degree. Apply $(S+1)^v\Delta^{2D}$ to the height and use (2) to obtain $\sum_i V_i^2\ll_{D,t'}\tau$.

It follows that $A\theta$ lies in a torus ball about zero of radius $C\sqrt\tau$. For uniform $\theta$, multiplication by any fixed nonzero integer preserves the uniform distribution. The probability that one of the possible absolute values of $A$ gives such a ball is at most
$$
 2^{D+t'}N\,(2\pi {\rm e} C^2\tau/d)^{d/2}
 \le 2^{D+t'}(2\pi {\rm e} C^2/K)^{d/2}.
$$
Choose $K$ so this is below one even at $d=1$. Fix a direction avoiding all those balls. Averaging the translation $w$ keeps at least $N$ times the shell measure and proves (1).

## Application to sixteen terms

Use the six-chart ordinary lift at $D=1$ with $s_1=17/24$; its multiplier is six. The labels may avoid only an ordinary quadratic of exact degree two. Apply (1) at $D=2,t=0,t'=1$. The input stencil has norm six, giving $s_2=1/3$, and the output parameters are $2D=4,v=3$. At $D=4,t=t'=3$ the input stencil coefficients are
$$
 (-1,2,2,-6,0,6,-2,-2,1).
$$
Their norm 22 gives $s_4=1/11$. The output has $2D=8,v=7$. Its square contrast has order fifteen, exactly available at $k=16$. Use a singleton $B$ in this last step. A constant word cannot have ordinary degree eight in this representation on sixteen values, by uniqueness of interpolation. Optimizing the three dimensions in turn gives the stated coefficient and logarithmic prefactor. [Fixed-length dimension optimization](polynomial-circle-lifts.md#optimizing-all-stages)

For a direct algebra check of the last step write $u_0,\ldots,u_{15}$ for the consecutive representatives. Put $L=(1,-1,-3,3,3,-3,-1,1)$ and
$$
 W=(1,-1,-7,7,21,-21,-35,35,35,-35,-21,21,7,-7,-1,1).
$$
From the eight consecutive input recurrences, Lean verifies $\sum_{j<16}W_j u_j^2=140(\sum_{j<8}L_ju_j)^2$. With Lean 4.33.1, run the first command in the pinned formal-conjectures checkout and the second from this repository. The axiom report lists propositional extensionality, classical choice, and quotient soundness. The Python test includes 42 two-stage projections and 18 examples in which the first square labels have lower ordinary degree and are nonconstant. The shell argument and the asymptotic optimization are written proofs. [Lean identity](../tools/erdos142/ParityShell.lean) · [Integer checker](../tools/erdos142/check_parity_shell.py)

~~~sh
lake env lean -DwarningAsError=true /path/to/ParityShell.lean
python3 tools/erdos142/check_parity_shell.py
~~~
