# Removing prime powers from rational polynomial progressions

Put $n=\lceil\log_2 k\rceil$. For each fixed $k\ge3$ there is a lower bound

$$
r_k(N)\gg_k N(\log N)^{1/(2n)}\exp[-C_k(\log N)^{1/n}],
\qquad C_k\le k^{29/80}(\log(2k))^{O(1)}.
$$

The previous bound on the coefficient was $k^{3/8}(\log(2k))^{O(1)}$. The gain comes from detecting two different large prime factors of a polynomial denominator by their simultaneous root conditions. After the smaller prime powers are removed, every remaining polynomial can be counted over a single prime field. The limit in $N$ is taken separately at each $k$. [Rational polynomial argument](rational-polynomial-lifts.md) · [Passage to the interval and stage optimization](polynomial-circle-lifts.md#transferring-a-polynomial-lift-to-integer-sets)

## A denominator lemma

Suppose $k$ is sufficiently large and $1\le D\le k^{1/4}$. Let $R(X)=F(X)/q$ have zero constant term, with $F\in\mathbb Z[X]$ of degree at most $D$, and choose the least positive common denominator $q\le H$ of the coefficients. Put $U=\lceil\sqrt{k}\rceil$ and

$$
B=\prod_{p\le8D}p^{\lfloor\log_p H\rfloor}
   \prod_{8D<p\le U}p^{\lfloor\log_p k\rfloor},
$$

with both products over primes. Suppose $R(0),\ldots,R(k-1)$ use fewer than $k/(8D^2)$ residues modulo one. Then $q/\gcd(q,B)$ is either one or a single prime $p$ satisfying $U<p\le k$.

For every $p\mid q$, $F$ is nonconstant modulo $p$ by the minimal choice of $q$. The value of $R(j)$ modulo one determines $F(j)$ modulo each divisor of $q$. A prime $p>k$ dividing $q$ would give at least $k/D$ different values by the polynomial root bound on the $k$ different inputs in $\mathbb F_p$.

Consider $8D<p\le k$, with $p^a$ the full power in $q$. The derivative of $F$ modulo $p$ is nonzero. The at most $D-1$ critical input classes occupy at most $(D-1)(k/p+1)<k/4$ of the indices. Above each of the remaining classes, two points with equal polynomial value modulo $p^a$ must agree modulo $p^a$. Indeed, for $p\mid t$,

$$
F(x+t)-F(x)=t(F'(x)+ct)
$$

for an integer $c$, and the parenthesized factor is a unit modulo $p^a$ if $p\nmid F'(x)$. Hence each output admits at most $D$ noncritical input classes modulo $p^a$. If $p^a\ge k$, the inputs are all distinct modulo $p^a$, giving more than $3k/(4D)$ outputs. Therefore $p^a<k$. This also shows that every prime in the denominator above $U$ occurs to the first power.

Two distinct such primes $p_1,p_2>U$ would have product greater than $k$. A given output has at most $D$ possible input residues in each field. The Chinese remainder theorem and the length of the input interval therefore give at most $D^2$ input indices for that output. There would be at least $k/D^2$ outputs. This excludes the pair and proves the lemma.

## Three circle grids

A circle set $T$ with multiplier $b$ lifts degree $D$ if, for every polynomial $P$ of actual degree at most $e\le D$ taking its first $k$ modular values in $T$, the fractional parts $\{bP(j)\}$ agree there with a real polynomial of degree at most $e$. The cost is $a_D=-\log\mu(T)$. In the range above a circle set exists with

$$
a_D\ll\left(\frac{D^{3/2}}{\sqrt{k}}+\frac{D^4}{k}\right)\log(2k). \tag{1}
$$

Here are the parameters. Write $H=(4k)^{3D^2+3D}$, $M=\lceil\sqrt{k/D}\rceil$, $L=DM$, and $b=B L!$. On the ordinary circle take a fine grid of $P_f=256k^2 bH^2$ cells, and a coarse grid of $P_c=4H$ cells. Also use a grid of $P_p=4k$ cells on the coordinate $\{Bt\}$. All cells are open. The thresholds for the number of visited cells are, respectively, $r_f=\lceil k/4\rceil$, $r_c=\lfloor k/(8D^2)\rfloor$ and $r_p=M$. They are at least two for sufficiently large $k$.

The fine grid tests all degree-at-most-$D$ words at length $k$. Their number is at most $W_f=[6P_f(D+1)k^{D+1}]^{D+1}$. On the ordinary coarse grid test the translated rational polynomials obtained by inverting independent same-cell difference matrices. The list has at most $W_c=H^2(kP_c+1)$ words. On the grid for $\{Bt\}$ test all translates of all rational polynomials $\sum_{\ell=1}^D c_\ell j^\ell/p$ with prime $p\le k$ and $0\le c_\ell<p$, together with constants. The number is at most $W_p=(1+k^{D+1})(kP_p+1)$. The last factor counts cell changes as the common translation moves around the circle. [First two lists and their derivation](rational-polynomial-lifts.md#the-finite-family-and-the-two-grids)

In each grid independently retain cells with probability $\rho_i=(4kW_i)^{-1/(r_i-1)}$. Conditional on the cell of any fixed point surviving, the chance that the grid retains an entire tested word with at least $r_i$ different cells is at most $1/(4k)$. Trim each coarse cell by $1/(8kP_c)$ at either end, trim each prime-grid cell by $1/(8kP_p)$ at either end in its own coordinate, and delete $\|bt\|\le1/k$. The total deterministic loss is at most $5/(2k)$ because both multiplication maps preserve Haar measure. Integrating the independent conditional estimates gives a realization with all three exclusions and surviving measure at least $(1-5/(2k))(1-3/(4k))\rho_f\rho_c\rho_p$.

Suppose all $P(j)$ survive and $P$ is nonconstant. The rational-rank lemma at the fine threshold applies to $D\le k^{1/4}$ for sufficiently large $k$. It supplies $P(j)=u+R(j)+E(j)$ modulo one after subtraction of an integer-coefficient polynomial, where $R(0)=0$, the coefficient denominator of $R$ is at most $H$, and $E$ is an ordinary polynomial of degree at most $\deg P$ with $|E(j)|\le H/P_f$. The translated $R$ therefore occupies exactly the same ordinary coarse cells. Different residues of $R$ are spaced by at least $1/H$. This gives fewer than $r_c$ residues, as required in the denominator lemma. [Rank and approximation proof](rational-polynomial-lifts.md#why-the-folded-coordinates-are-polynomial)

The errors after multiplying by $B$ are still smaller than the prime-grid trim. By the denominator lemma $BR$ has either integral coefficients or a single prime denominator $p\le k$. Its translated word is one of the words tested by the prime grid. In the prime case distinct residues remain separated in that grid, and so its values use fewer than $M$ residues. Reduction of its numerator modulo $p$ is nonconstant. All $p$ input residues occur among the first $k$ indices and no output has more than $D$ preimages in the field. Thus $p<DM=L$. In both cases $bR(j)$ is integral for every integer $j$. The real numbers $b(u+E(j))$ lie in an interval of diameter smaller than $1/k$. The cut around the integers makes their floors identical. This proves the claimed lift for the actual degree of $P$. Constant inputs lift directly.

For the cost, $\log B\le8D\log H+U\log k$ and $\log L!\le L\log k$. Consequently $\log(4kW_f)\ll D(D^3+\sqrt{k}+DM)\log(2k)$, $\log(4kW_c)\ll D^2\log(2k)$, and $\log(4kW_p)\ll D\log(2k)$. Dividing the three estimates by their respective thresholds minus one gives (1).

## The exponent coefficient

Use the cheaper of (1) and the previous $D^2\log(2k)/\sqrt{k}$ cost for degrees $D=2^j\le k^{1/4}$. At the other degrees keep the previous construction. Put $x=\log D/\log k$. Up to logarithmic factors the old cost has power $2x-1/2$ and the new cost has power $\max(3x/2-1/2,4x-1)$. The gain in the logarithm of the geometric mean of the costs, in units of $\log k$, is

$$
\int_0^{1/5}\frac{x}{2}\,dx+
\int_{1/5}^{1/4}\left(\frac12-2x\right)\,dx=\frac1{80}.
$$

The Rankin coefficient is $n(2^{n-1}\prod_{j=0}^{n-2}a_{2^j})^{1/n}$. The discrete sum differs from the integral by $O(1/\log k)$ after normalization because the integrand is piecewise linear and the mesh is $\log 2/\log k$. Polylogarithmic factors in the costs contribute $O(\log\log(2k))$ to the log coefficient. Applying the old $3/8$ exponent calculation with these new upper estimates gives $3/8-1/80=29/80$. [Earlier sum and normalization](rational-polynomial-lifts.md#cost-and-the-interval-estimate)

## Checks

Run the independent finite checks with

~~~sh
python3 tools/erdos142/check_prime_lifts.py
~~~

The checker tests 336 prime-power examples, 546 examples with two prime moduli and independently chosen reductions, and 3628 rational denominator cases. It also checks the exponent integral and its discrete approximation for $20\le n\le500$. The ranges are deterministic. Lean 4.33.1 checked the prime-power cancellation and the two-residue-list bound with warnings treated as errors. Both declarations use only propositional extensionality, classical choice and quotient soundness. Run `lake env lean -DwarningAsError=true /path/to/PrimeLifts.lean` in the pinned formal-conjectures checkout. The measure estimate and the passage to $r_k(N)$ are written proofs. [Python tests](../tools/erdos142/check_prime_lifts.py) · [Lean declarations](../tools/erdos142/PrimeLifts.lean)
