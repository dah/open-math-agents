# Cap-set capacity controls sumsets and entropy

Let $p$ be an odd prime and let $\Theta_p=\sup_{m\ge1}r_3(\mathbb F_p^m)^{1/m}$, where the forbidden progression has nonzero step. Write $\rho_p=\log_p\Theta_p$ and $\delta_p=1-\rho_p>0$. For every finite set $A$ in a vector space over $\mathbb F_p$, let $m_A(x)$ count ordered pairs in $A^2$ summing to $2x$. Then

$$
        \sum_{x\in A}m_A(x)^{-\delta_p}\le |A+A|^{\rho_p}.             \tag{1}
$$

In particular, every three-term-free $A$ satisfies $|A|\le |A+A|^{\rho_p}$. The exponent is sharp over all dimensions, since caps approaching the capacity have at most the full ambient group as their sumset. This gives an obstruction to the geometric lower-bound method for the ordinary interval. For any midpoint height block $B$ in $\mathbb T^a$ of the kind specified below,

$$
 \mu(B)\ \le\ \kappa^a\mu^*(B+B),\qquad
 \kappa=\inf_{\lambda>0}\frac{e^{\lambda/3}(1-e^{-\lambda})}{\lambda}
        =0.84143\ldots .                                                \tag{2}
$$

Here $\mu^*$ denotes outer Haar measure, which covers sets whose sumset has not been assumed measurable. Thus even using the actual sumset in the shell construction leaves its coefficient at least $2\sqrt{2\log(1/\kappa)}=1.1752\ldots$, in every dimension. The obstruction applies to that construction of lower bounds. The true rate of $r_3(N)$ remains open. [Sumset-based lower bound](compressed-torus-block.md) · [Ellenberg and Gijswijt's monomial bound](https://annals.math.princeton.edu/wp-content/uploads/annals-v185-n1-p08-p.pdf)

## A random linear projection

Take $A$ nonempty, $s=|A+A|$, and choose a target vector space of cardinality $q$, the least power of $p$ at least $2s$. Choose a uniform linear map $L$ from the span of $A$ to that space, by assigning a uniform independent image to each basis vector. A fixed nonzero vector lies in its kernel with probability $1/q$.

A center $z\in A$ is good if $L(t)\ne L(2z)$ for all $t\in(A+A)\setminus\{2z\}$. Each center is good with probability at least $1-(s-1)/q\ge1/2$. Write $Y$ for the good centers. At a good center, $L(x)=L(z)$ for $x\in A$ implies $x=z$ by using $t=x+z$. Thus $L$ is injective on $Y$, and every ordered pair in $L(Y)$ summing to $2L(z)$ comes from a pair summing to $2z$. Consequently $m_{L(Y)}(L(z))\le m_A(z)$.

The ambient capacity inequality $\sum_{y\in C}m_C(y)^{-\delta_p}\le q^{\rho_p}$ holds for every $C$ in the target. It follows by sampling affine subspaces, deleting progressions and taking Cartesian powers. Applying it to $C=L(Y)$ and averaging gives $\sum_{z\in A}m_A(z)^{-\delta_p}\le 2(2p)^{\rho_p}s^{\rho_p}$. For $A^t$ both the midpoint count at a fixed word and the sumset cardinality are products. Taking $t$th roots and sending $t$ to infinity removes the constant, proving (1). [Proof of the ambient capacity inequality](cap-entropy.md#a-negative-moment-at-the-exact-capacity-exponent)

## Sum entropy with prescribed marginals

Let $X,X'$ be independent draws from any law $P$ on a finite $\mathbb F_p$-vector space. Use natural logarithms and let $H_*(P)$ be the maximum of $H(Y+Z)$ over all couplings with both marginals $P$. Write $D=D_{\mathrm{KL}}(\mathcal L(2X)\,\|\,\mathcal L(X+X'))$. Then

$$
 D\le\frac{\rho_p}{\delta_p}\,[H_*(P)-H(P)]
   \le\frac{3\rho_p}{\delta_p}\,[H(X+X')-H(P)].                      \tag{3}
$$

The first constant is sharp uniformly over dimensions. For a uniform law on a cap of size $r$, $D=H(P)=\log r$ and $H_*(P)$ is at most the logarithm of the group size. This gives the sharpness by the definition of $\Theta_p$. At fixed $p$ ordinary Shannon entropy increase therefore controls the divergence. For uniform integer sets the divergence can grow while that increase approaches its minimum. [Integer examples and proof](renyi-sum-entropy.md#uniform-examples-with-nearly-minimum-shannon-entropy-increase)

For rational $P$, take the set $T_t$ of length-$t$ words with empirical law $P$, using $t$ divisible by all its denominators. This set has size $\exp(tH(P)+O_G(\log t))$ by multinomial counting. For every $x\in T_t$, each pair of type words counted at $x$ has independent probability $e^{-2tH(P)}$. Hence

$$
 m_{T_t}(x)\le e^{2tH(P)}\prod_i(P*P)(2x_i)=e^{t(H(P)-D)}.
$$

Each output word of $T_t+T_t$ comes from a joint empirical law with both marginals $P$, and its output type has entropy at most $H_*(P)$. There are at most $(t+1)^{|G|^2}$ joint types and at most $e^{tH_*(P)}$ words for each resulting output type. Apply (1), take logarithms and divide by $t$ to get the first inequality. For general $P$ approximate on its support by rational laws. The divergence converges since $(P*P)(2x)\ge P(x)^2$ at every support point. The maximum entropy of couplings is upper semicontinuous by compactness of their probability simplex, as required for the limit.

For the second inequality, take any coupling $(Y,Z)$ and let $W$ be an independent draw from $P$. The pair $(Y+W,Z-W)$ determines $Y+Z$. Conditional on $Y+Z$, the pair has entropy at least $H(W)$ by further conditioning on $(Y,Z)$. Thus $H(Y+Z)+H(W)\le H(Y+W)+H(Z-W)$. For independent $X,X',W$, the same argument using $(X+W,X'+W)$ gives $H(X-X')+H(W)\le2H(X+W)$. Substitution proves (3).

## The geometric obstruction

Suppose there is a height $F$ and a fixed nonzero integer $b$ such that $F(x)+F(z)\ge2F(y)$ for every midpoint $x+z=2y$ in $B$, with strict inequality if $b(x-z)\ne0$. No boundedness of $F$ is needed here. For $p\nmid 2b$ and a translated $p$-grid, write $A_w=\{j\in\mathbb F_p^a:w+j/p\in B\}$. Any fixed type class in $A_w^t$ is three-term-free. Indeed the sum of coordinate heights is constant on the type, whereas a nonconstant progression has positive total midpoint surplus. A largest type class has size at least $|A_w|^t/(t+1)^{|A_w|}$. Apply (1) to this cap, bound its sums by $(A_w+A_w)^t$, and let $t\to\infty$. This proves $|A_w|\le|A_w+A_w|^{\rho_p}$, including the empty slice.

If $B+B\subseteq E$ with $E$ measurable, the grid sums are contained among $j$ with $2w+j/p\in E$. Averaging $w$ and applying concavity gives

$$
 p^a\mu(B)\le (p^a\mu(E))^{\rho_p},
 \qquad
 \mu(B)\le (\Theta_p/p)^a\mu(E)^{\rho_p}.
$$

The digit alphabet $0,\ldots,(p-1)/2$ has ordinary midpoint equality whenever it has modular midpoint equality. In its Cartesian powers a largest class of constant sum of squared digits is a cap and loses at most a polynomial factor in the power. Hence $\Theta_p\ge(p+1)/2$ and $\rho_p\to1$ as $p\to\infty$. Ellenberg and Gijswijt's monomial estimate gives $\limsup_{p\to\infty}\Theta_p/p\le\kappa$ by setting the generating parameter to $e^{-\lambda/p}$ and integrating its limiting geometric sum. Take arbitrarily large primes and then the infimum over $E$ to obtain (2). [Monomial calculation](midpoint-block-obstruction.md#a-limitation-uniform-in-the-block-dimension)

## A density on a height block

Let $X$ have any probability density $f$ supported on $B$ with finite differential entropy $h(X)=-\int f\log f$ relative to Haar probability. There is a coupling $(Y,Z)$ with both marginals equal to the law of $X$ for which

$$
 h(Y+Z)-h(X)\ge a\log(1/\kappa).
$$

For two independent draws one always has $h(X+X')-h(X)\ge (a/3)\log(1/\kappa)$. These inequalities also limit how far nonuniform weights can reduce sum entropy in a height block.

For any finite law $P$ supported on a translated grid slice $A_w$, its type classes are caps. The type-size and sum-type estimates used for (3) give $H(P)\le\rho_p H_*(P)$. The same compactness argument extends this from rational to arbitrary masses. Also $H_*(P)-H(P)\le3[H(P*P)-H(P)]$ by the coupling argument above.

To pass to $f$, let $T_p g(w)$ average $g$ on the translated $p$-grid. For any $g\in L^1(\mathbb T^a)$ this converges in $L^1(dw)$ to $\int g$. Indeed $T_p$ is a contraction, and for a trigonometric polynomial every nonconstant frequency averages to zero at all sufficiently large primes. Apply this to $f$, $f\log f$, and $f$ times a countable uniformly dense family of continuous test functions. By taking a subsequence and suitable common shifts $w_p$, their sample averages all converge to their integrals. Set $f=0$ off $B$, and normalize the sampled values on each grid to a law $P_p$. The translated grid laws converge weakly to $f$ and

$$
 H(P_p)=a\log p+h(X)+o(1),
$$

by the formula for Shannon entropy of normalized weights. For each $p$ choose a coupling attaining $H_*(P_p)$. Along a further subsequence these couplings converge weakly to a coupling of two copies of the law of $X$. Its sum is the weak limit of the grid sums by continuity of addition. Adding independent uniform noise on a half-open cube of side $1/p$ preserves that limit and gives differential entropy exactly $H_*(P_p)-a\log p$, since the output cells are disjoint. Differential entropy on a compact torus is upper semicontinuous under weak convergence, with value $-\infty$ for singular laws, by lower semicontinuity of relative entropy to Haar measure. Hence the limiting sum entropy is at least $\limsup[H_*(P_p)-a\log p]$. Now $H_*(P_p)-H(P_p)\ge (1/\rho_p-1)H(P_p)$ and $\liminf(1/\rho_p-1)\log p\ge\log(1/\kappa)$. This proves the coupled bound. For the independent bound take the product of the grid marginals, which converges to the independent product, and use the factor-three estimate before adding the cube noise.

## Verification

Run `python3 tools/erdos142/check_cap_sumsets.py`. The verifier covers 52,365 set-map pairs over the fields with three and five elements. It checks injectivity on every good set, the true midpoint count at each image and the exact total number of collisions at each center over all linear maps. It also enumerates 1,047 rational couplings over the three-element group through denominator eight, checking the entropic inequalities by integer powers. The passage to capacities and the geometric estimates are written proofs. [Deterministic checker](../tools/erdos142/check_cap_sumsets.py)
