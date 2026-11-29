# Entropy growth under sums of prime-power dilates

Let $p$ be prime, let $e\ge2$, and let $G$ be a finite abelian group killed by $p^e$. Suppose multiplication by $p^m$ is injective on the support of $X$, where $1\le m<e$. If $X_0,\ldots,X_m$ are independent copies of $X$ and every $u_j$ is coprime to $p$, then

$$
 H\left(\sum_{j=0}^m u_j p^jX_j\right)\ \ge\ \frac{e}{e-m}H(X).       \tag{1}
$$

Here $H$ is Shannon entropy with natural logarithms. The coefficient is sharp for every $p,e,m$. It remains sharp when all supports must be free of three-term progressions with nonzero step. For $p=2,m=1$, (1) bounds the endpoint set used to compare abelian progression-free sets with the ordinary interval problem. [Earlier comparison and definition of the endpoint set](abelian-cap-compression.md)

## Conditional entropy at each power

Write $h_i(X)=H(p^iX\mid p^{i+1}X)=H(p^iX)-H(p^{i+1}X)$. These numbers are nonnegative, vanish for $i\ge e$, and sum to $H(X)$. For arbitrary independent finite-valued variables $Y_j$ on $G$, integers $r_j\ge0$, and units $u_j$, let $Z=\sum_j u_jp^{r_j}Y_j$. Then

$$
                   h_i(Z)\ge\max_j h_{i+r_j}(Y_j).                       \tag{2}
$$

Condition on the tuple $C=(p^{i+r_j+1}Y_j)_j$. It determines $p^{i+1}Z$, so conditioning on $C$ gives a lower bound on $h_i(Z)$. Given $C$, the summands of $p^iZ$ remain independent because the conditioning fixes one function of each independent input. Further conditioning on every summand except the $j$-th leaves its entropy unchanged and turns the sum into its translate. Multiplication by $u_j$ is an automorphism. Averaging over $C$ gives $h_i(Z)\ge h_{i+r_j}(Y_j)$ for every $j$.

Under the injectivity assumption $H(X)=H(p^mX)$, hence $h_i=0$ for $i<m$. Apply (2) at shifts $0,\ldots,m$. For any $t>0$ with $T_t=\{i:h_i\ge t\}$ nonempty, the set of indices where the maximum in (2) is at least $t$ equals $T_t-\{0,\ldots,m\}$. It lies in $[0,e-1]$ and contains $T_t$ together with the $m$ integers immediately below $\min T_t$. Integrating in $t$ gives

$$
 H(Z)\ge H(X)+m\max_i h_i\ge H(X)+\frac{m}{e-m}H(X).
$$

For arbitrary $X$, even when the multiplication map has collisions, the shifts $0,1$ give

$$
 H(u_0X_0+u_1pX_1)\ge H(X)+\sum_{i=0}^{e-1}(h_{i+1}-h_i)_+.
$$

This last sum is at least $\max_i h_i-h_0$, by telescoping up to an index attaining the maximum. The adjacent-level estimate with zero initial layer is also checked in Lean. [Formal lemmas](../tools/erdos142/DilateEntropy.lean)

## Sharpness and progression-free supports

In $G=(\mathbb Z/p^e)^d$ take $X$ uniform on the box $[0,p^{e-m})^d$ of integer representatives. Multiplication by $p^m$ is injective there, and $H(X)=(e-m)d\log p$. The entropy of any output is at most $ed\log p$, proving equality in (1). In particular the sum is uniform on the whole group for every allowed choice of units.

For a progression-free example take a largest level of the ordinary sum of the squares of the coordinates in the same box. With $M=p^{e-m}$ this level has at least $M^d/(1+d(M-1)^2)$ points. Since $2(M-1)<p^e$, any modular three-term progression in it satisfies the ordinary midpoint equation in every coordinate. Equal squared norms then force its endpoints to agree with the midpoint. A uniform point on the level has entropy at least $d\log M-O_{p,e}(\log d)$. The ambient output bound $ed\log p$ rules out any larger coefficient in (1) as $d\to\infty$.

## Endpoint sets of progression-free sets

Let $A\subset G$ have $n>0$ points and contain no $k$-term progression with nonzero step, including a progression whose terms repeat. In a group killed by $2^e$, doubling is injective on $A$. Otherwise two distinct points with the same double alternate in a progression of any length. Taking uniform inputs gives, for either sign,

$$
    |\{2a\pm b:a,b\in A\}|\ge n^{e/(e-1)} .
$$

For the minus sign this replaces the exponent $1-c/\log(2^e)$ on endpoint-set size in the earlier general bounded-exponent proof by the sharp $(e-1)/e$. In particular if $|A+A|=Kn$, the inclusion $2\cdot A-A\subset A+A-A$ and the Plünnecke–Ruzsa bound $|A+A-A|\le K^3n$ imply $|A+A|\ge n^{1+1/(3(e-1))}$. Sharpness above concerns the endpoint exponent. The sumset estimate uses an additional inequality. [Petridis, Theorem 1.2](https://arxiv.org/html/1101.3507v3#S1)

When $4G=0$, a partial transversal of the fibers of doubling is exactly a strongly $k$-progression-free set for each $k\ge3$. Indeed $x+z=2y$ implies $2x=2z$, so injectivity first gives $x=z$ and then $x=y$. In this case both endpoint maps on $A^2$ are injective. Doubling $2a\pm b=2c\pm d$ gives $2b=2d$, hence $b=d$. Cancellation and injectivity give $a=c$. This proves the exact endpoint cardinality $n^2$. The bounded-exponent argument gives no asymptotic equivalent for $r_k(N)$ in the integers.

## Verification

Run `python3 tools/erdos142/check_dilate_entropy.py` from the repository root. The script checks (2) using rational comparisons of exponentiated entropies, with seed 142, masses 1 through 3, and at most four atoms per input. It tests five groups of exponents 4 through 27 and four shift profiles. It enumerates every nonempty subset in the three groups $\mathbb Z/4,\ (\mathbb Z/4)\times(\mathbb Z/2),\ (\mathbb Z/4)^2$. It also enumerates every nonempty level set for $2\le e\le11$ and checks exact uniformity of the output in dimensions one and two for the prime powers listed in the script. [Integer verifier](../tools/erdos142/check_dilate_entropy.py)
