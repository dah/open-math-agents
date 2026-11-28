# A two-interval construction for the four-term problem

28 November 2026. With natural logarithms, the construction gives

$$
 r_4(N)\gg N(\log N)^{1/4}
 \exp\!\left[-2\sqrt{2\log(9/5)\log N}\right].
$$

The coefficient of $\sqrt{\log N}$ is $2.1684771890\ldots$. O'Bryant's stated general bound gives $2\sqrt{2\log 2}=2.354820\ldots$ at $k=4$ in these units. The published three-term bound of Elsholtz, Hunter, Proske and Sauermann also applies to four terms by monotonicity and gives $2.220039\ldots$. Here the geometric restriction uses all four terms. The resulting lower bound leaves the fixed-four asymptotic open. [O'Bryant, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59) · [Elsholtz, Hunter, Proske and Sauermann, Theorem 1.1](https://arxiv.org/html/2406.12290v1)

## Two arcs

In $\mathbb T=\mathbb R/\mathbb Z$, take the open arc of radius $1/6$ about zero and the open arc of radius $1/9$ about $1/2$. Their union $T$ has measure $5/9$. Write each point of $T$ as $t=s/2+u\pmod1$, where $s=0$ on the long arc and $s=1$ on the short arc, and $u$ is the signed displacement from its own center. Define $H(t)=u^2+s$. It takes values in $[0,2]$.

Suppose $t_0,t_1,t_2,t_3$ is a modular arithmetic progression of step $h$ in $T$. Set $D_1=u_0+u_2-2u_1$ and $D_2=u_1+u_3-2u_2$. Each defect is a multiple of $1/2$ of absolute value less than $2/3$, so its only possibilities are $0,\pm1/2$. The defect at a triple is zero precisely when the two endpoint labels agree. This follows by reducing the midpoint equation modulo one.

If $D_1=0$, then $D_2=u_3-3u_2/2+u_0/2$, whose absolute value is strictly less than $(1+3/2+1/2)/6=1/2$. Thus $D_2=0$. Reversing the progression handles $D_2=0$. If both defects are nonzero, each constituent triple has endpoints on different arcs. A short-arc middle would give absolute defect strictly less than $1/6+3/9=1/2$. Consequently both middle points lie on the long arc and both outer points on the short one.

These two cases give
$$
 4(u_1-u_0)^2\le H(t_0)+H(t_3)-H(t_1)-H(t_2).
$$
In the zero-defect case, the displacements form an ordinary arithmetic progression and the sheet labels cancel. The quadratic terms give equality. In the other case the two outer labels contribute two. The surplus is at least $2-2/36$, while $4(u_1-u_0)^2<4(1/6+1/9)^2$. Since $2(u_1-u_0)$ represents $2h$ modulo one, the same height surplus bounds $\|2h\|_{\mathbb T}^2$.

## Transfer to the integer interval

On $T^n$ with its normalized uniform measure, the sum of the $n$ coordinate heights has variance at most $n$, since each independent height is in $[0,2]$. At least three quarters of the product mass lies in an interval of length $4\sqrt n$. For $0<\delta\le1$, some bucket of width at most $\delta^2/4$ therefore defines a shell $S$ of ambient torus measure at least $c(5/9)^n\delta^2/\sqrt n$ for an absolute $c>0$. Four points of a modular progression in the shell have total outer height minus total inner height at most $\delta^2/2$. The sum of the one-coordinate inequalities shows that their doubled step has torus Euclidean norm less than $\delta$.

Take $\delta=\sqrt n\,N^{-1/n}/8$. For a uniform direction $\theta\in\mathbb T^n$, each $2j\theta$ is uniform for $1\le j\le N$. The volume of the Euclidean unit ball in dimension $n$ is at most $(2\pi\mathrm e/n)^{n/2}$, by integrating $\exp(-n\|x\|_2^2/2)$ over the unit ball and over all space. Hence the probability that any of those $N$ multiples lies in the torus ball of radius $\delta$ is at most $(\sqrt{2\pi\mathrm e}/8)^n<1$. Fix a direction avoiding all of them. For a uniform translate $w$, the expected number of $1\le i\le N$ with $w+i\theta\in S$ is $N\mu(S)$. Such an index set has no nonconstant four-term progression, since its positive integer step $j$ would give $\|2j\theta\|_2<\delta$. Some translate thus gives
$$
 r_4(N)\gg N\sqrt n\exp[-n\log(9/5)-2(\log N)/n].
$$
Take $n$ to be a nearest integer to $\sqrt{2\log N/\log(9/5)}$. Then $\delta\to0$, rounding changes the exponent by $O(1/n)$, and $\sqrt n\asymp(\log N)^{1/4}$.

## Optimality among two antipodal arcs

Suppose the arcs have radii $a\ge b>0$ about $0$ and $1/2$, are disjoint, and admit any bounded measurable height $F$ satisfying
$$
 F(t_0)+F(t_3)-F(t_1)-F(t_2)\ge c\|q h\|_{\mathbb T}^2
$$
for all four-term progressions of step $h$ in their union, with $c>0$ and nonzero integer $q$. Then $a\le1/6$ and $a+3b\le1/2$. In particular $2(a+b)\le5/9$. The arcs above attain this maximum.

It suffices to exclude strict violations. Shorten both arcs by a sufficiently small $\eta>0$ that the proposed strict violation persists. Convolve $F$ with a nonnegative smooth kernel of integral one supported in $(-\eta,\eta)$, extending $F$ arbitrarily off the original arcs. Every common shift in that range preserves the progression and its step and stays in the original arcs. The smoothed height therefore satisfies the same inequality on the shortened arcs. Use $a,b$ for their radii and $F_0(u)=F(u)$, $F_1(u)=F(1/2+u)$ for their smooth heights.

Ordinary progressions of sufficiently small step $h$ through an interior point $u$ give $2F_0''(u)\ge c q^2$ by Taylor expansion. Thus $F_0'$ is strictly increasing. For $|u|<b$, the progression $u,\,1/2+u+h,\,u+2h,\,1/2+u+3h$ has nonnegative height surplus for both signs of sufficiently small $h$. Its surplus vanishes at zero, so the derivative there vanishes. This gives $F_1'(u)=F_0'(u)$. In particular $F_1=F_0+C$ on $(-b,b)$.

If $a>1/6$, then for every $u$ sufficiently close to zero the three points $1/2+u$, $1/6+u$ and $-1/6+u$ form a complete orbit under adding $1/3$ in the union. Starting the four-term progression at each of its three points gives three nonnegative height surpluses with sum zero. All three heights must coincide. Thus $F_0(1/6+u)=F_0(-1/6+u)$ on an open interval, contrary to the strict increase of $F_0'$.

If $a+3b>1/2$, choose
$$
 \max(0,1/2-a-b)<s<\min(2b,1/4),\qquad t=2s-1/2<0.
$$
The interval for $s$ is nonempty because $a\ge b$ and $a+3b>1/2$. There is a $v$ such that $v,v+s\in(-a,a)$ and $v+t,v+t+s\in(-b,b)$. Indeed, the possible values of $v$ form the intersection of two intervals with centers $-s/2$ and $-s/2-t$ and radii $a-s/2,b-s/2$, and $|t|<a+b-s$. The four points $v, v+s, 1/2+v+t, 1/2+v+t+s$ now form a progression of step $s$. The two appearances of $C$ in its height surplus cancel. The resulting surplus is
$$
 [F_0(v+t+s)-F_0(v+t)]-[F_0(v+s)-F_0(v)]<0
$$
because $s>0$, $t<0$ and $F_0'$ is strictly increasing. This proves the second restriction and completes the optimality argument.

## Verification

Lean 4.33.1 checks the classification, the height inequality and the congruence for the doubled step in units of $1/18$. The audit of the two main declarations returned only `propext`, `Classical.choice` and `Quot.sound`. A separate integer checker enumerated every ordered modular four-term progression in the selected arcs across every cyclic group of order 2 through 180. It verified 200,283 progressions, of which 192,523 lifted ordinarily and 7,760 had both outer points on the short arc. Run `python3 tools/erdos142/check_four_torus.py --max-modulus 180`. The product-shell, volume and translation steps above are written proofs. [Lean geometry](../tools/erdos142/FourTorus.lean) · [Exhaustive checker](../tools/erdos142/check_four_torus.py)
