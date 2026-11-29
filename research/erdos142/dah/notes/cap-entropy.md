# An exact entropy constant from progression-free capacity

Let $p$ be odd and prime and let $\Theta_p=\sup_{d\ge1}r_3(\mathbb F_p^d)^{1/d}$ be the three-term cap-set capacity. Put $\rho=\log_p\Theta_p$ and $\delta=1-\rho$. Products of caps show the supremum is also a limit. The polynomial-method bound gives $0<\delta<1$. For every law $P$ on $G=\mathbb F_p^d$, taking $X,X'$ to be independent with law $P$, one has
$$
 D(2X\,\|\,X+X')\le \frac{\rho}{1-\rho}\,[\log|G|-H(P)] . \tag{1}
$$
The constant is optimal over all dimensions and laws. In particular,
$$
 \rho=\sup_{d,P:\,H(P)<\log|G|}
 \frac{D(2X\,\|\,X+X')}{D(2X\,\|\,X+X')+\log|G|-H(P)} .
$$
This concerns finite vector spaces. The corresponding integer upper-bound problem has a different dependence on density, and arbitrary integer laws require a stronger entropy constraint. [Integer comparison and counterexample](pinned-entropy.md) · [Ellenberg and Gijswijt, Theorem 4](https://annals.math.princeton.edu/wp-content/uploads/annals-v185-n1-p08-p.pdf)

## A negative moment at the exact capacity exponent

For a nonempty $A\subseteq G$ let $m_A(x)=|\{(y,z)\in A^2:y+z=2x\}|$. Then
$$
 \sum_{x\in A} m_A(x)^{-\delta}\le |G|^{1-\delta}. \tag{2}
$$
More generally take $3\le k\le p$, any specified position of the progression, and its number of signed steps through $x$, including zero. The same proof gives (2) with $\rho=\sup_d\log_{p^d}r_k(\mathbb F_p^d)$ and $\delta=1-\rho$, including the trivial case $\delta=0$.

Let $Q=|G|$ and $B_h=\{x\in A:m_A(x)\le h\}$ for $1\le h\le Q$. When $Q/(2h)\ge1$, choose a uniform affine subspace having $M$ points, with $M$ the largest power of $p$ at most $Q/(2h)$. One-point and two-distinct-point inclusion probabilities are $M/Q$ and $M(M-1)/(Q(Q-1))$ by affine transitivity. There are at most $|B_h|(h-1)$ ordered nonconstant progressions in $B_h$. Deleting one point per captured progression leaves at least $|B_h|M/(2Q)$ points for some sample. The remaining set has at most $M^\rho$ points by the definition of capacity. Since $M>Q/(2ph)$, this gives
$$
 |B_h|\le 2(2p)^\delta Q^\rho h^\delta.
$$
For $h>Q/2$ the same bound follows from $|B_h|\le Q$. Grouping $m_A(x)$ into dyadic intervals now bounds the left side of (2) by $O_p(1+\log Q)Q^\rho$. In $A^n$ the pinned counts are products of the individual counts, because all coordinate steps may be chosen independently. Take $n$th roots and send $n$ to infinity to obtain (2) with constant one. Equality holds for the full group. A larger $\delta$ would contradict the definition of capacity on progression-free sets.

## From sets to arbitrary laws

First let $P$ have rational masses and take $n$ through multiples of their denominators. The class $T_n$ of words with empirical law $P$ has size $\exp(nH(P)+O_G(\log n))$. Each such word has $P^{\otimes n}$-probability $e^{-nH(P)}$. Thus every $x\in T_n$ satisfies
$$
 m_{T_n}(x)\le e^{2nH(P)} \prod_{i=1}^n (P*P)(2x_i),
$$
where convolution is of ordinary probability masses. Substitute this upper bound for each count in (2). Take logarithms, divide by $n$, and use
$$
 D(2X\,\|\,X+X')=-H(P)-\sum_x P(x)\log((P*P)(2x)).
$$
The result is $(1-\delta)H(P)+\delta D\le(1-\delta)\log Q$, which is (1). Approximate any law by rational ones on its support. Every denominator at a support point is at least $P(x)^2$, so the terms converge. For sharpness take a uniform law on a cap of size $r$. Each pin has one representation, giving $H=D=\log r$. Caps approaching the capacity now force the stated coefficient.

A stronger variational lower estimate retains the constraint that both endpoints have empirical law $P$. Define $J(P)$ as the largest $H(Y,Z\mid X)$ over joint laws with all three marginals $P$ and $Y+Z=2X$. Then
$$
 \rho\ge \frac{H(P)-J(P)}{\log Q-J(P)}
$$
whenever the denominator is positive. For a fixed rational type, group the endpoint pairs counted by $m_{T_n}(x)$ by their joint empirical law. There are at most $(n+1)^{Q^3}$ classes. At fixed center word $x$ each class has at most $e^{nH(Y,Z\mid X)}$ members by the multinomial theorem. Equation (2) gives the assertion. For arbitrary $P$, compactness gives $\limsup_{i}J(P_i)\le J(P)$ when rational $P_i\to P$, which suffices by passing to the inequality $H(P_i)-\delta J(P_i)\le\rho\log Q$. Also $J(P)\le H(P)-D$: conditional relative entropy against the pair of independent $P$ draws conditioned to sum to $2X$ is nonnegative. Thus the refined estimate includes (1).

## Strict improvement over the power of a single finite cap

Suppose $C\subsetneq G$ is a cap of size $r>\sqrt Q$. Then $\Theta_p>r^{1/d}$. Take $P_t=(1-t)U_C+tU_G$ for small $t>0$ and put $c=r/Q$. This law assigns total probability $u=1-(1-c)t$ to $C$. The midpoint of two independent draws belongs to $C$ with probability
$$
 v=(1-t)^2/r+(2t-t^2)c .
$$
Indeed two draws from $C$ must coincide to have their midpoint in $C$, and a sum with an independent uniform draw is uniform. Testing just membership in $C$ bounds $D(2X\|X+X')$ below by the binary relative entropy $d(u\|v)$. The Shannon entropy deficit is exactly $d(u\|c)$ because $P_t$ is constant on each part.

At $t=0$ the ratio $d(u\|v)/d(u\|c)$ equals $\log r/\log(Q/r)$. Put $z=(1-c)t$. The numerator expands as $\log r+z\log z+O_C(z)$ and the denominator as $\log(Q/r)+z\log z+O_C(z)$. Since $\log r>\log(Q/r)$, the ratio increases strictly for sufficiently small $t>0$. Now (1) gives the claim. In particular, once the finite exponent exceeds $1/2$, no single finite cap realizes the limiting capacity by its ordinary Cartesian powers.

For a numerical illustration on just $\mathbb F_3$, masses $(0.49,0.49,0.02)$ give midpoint masses $(0.2597,0.2597,0.4806)$. Formula (1) already gives $\Theta_3\ge2.00863\ldots$, exceeding the two-point one-dimensional cap. Larger known constructions give stronger numerical bounds. The illustration tests the distributional formula. [Finite checker](../tools/erdos142/check_pinned_entropy.py)
