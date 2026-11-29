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

The same $5/9$ bound holds for every measurable circle set when $3\nmid q$. For odd $q$ the optimal measure is $1/2$. [Nine-point obstruction and prime-grid test](four-circle-obstructions.md)

## Optimality among all unions of two arcs

The measure $5/9$ is best possible among **all** unions of two disjoint open arcs for the four-point height inequality used here. The centers may be anywhere. More precisely, let $T$ be such a union and suppose a bounded measurable $F:T\to\mathbb R$ satisfies
$$
 F(t_0)+F(t_3)-F(t_1)-F(t_2)\ge c\|qh\|_{\mathbb T}^2
$$
for all four-term progressions of step $h$ in $T$, where $c>0$ and $q$ is any nonzero integer. Then $\mu(T)\le5/9$.

Suppose the measure exceeds $5/9$. Shorten both arcs by a sufficiently small amount so their combined measure still exceeds $5/9$. Convolution with a nonnegative, compactly supported smooth kernel of integral one gives a smooth height on the shortened arcs with the same inequality. Indeed a sufficiently small common shift of any four selected points stays in the original arcs and preserves their step. Write $L\ge S>0$ for the shortened arc lengths and retain the notation $F$.

**Local convexity.** Apply the inequality to ordinary progressions of small real step $h$ near an interior point $t$. Taylor expansion gives $2F''(t)\ge c q^2$, so $F'$ is strictly increasing on each arc. At any $t$ for which $t,t+1/2$ are interior, consider the progression of step $1/2+h$ starting at $t$. Its surplus is zero at $h=0$ and nonnegative on both sides, so differentiation gives $F'(t)=F'(t+1/2)$. If an arc had length greater than $1/2$, these two derivatives could be taken within the same ordinary arc. Hence $L\le1/2$.

**The two gaps.** We show that each gap has length at least $\min(S,1/4)$. Orient the circle so the long arc is $(0,L)$ and the short one is $(L+g,L+g+S)$, with $g$ the gap under consideration. Reversing orientation allows either gap. If $g<\min(S,1/4)$, the folded short interval $(L+g-1/2,L+g+S-1/2)$ overlaps $(0,L)$, since $g<1/2$ and $L+S>1/2$. The two local heights have equal derivative on this overlap by the half-step identity. After subtracting a constant from the folded short-arc height, they give a single smooth strictly convex function $f$ on their union.

Choose $h$ just above $g$ with $h<\min(S,1/4)$ and $3h<g+L+S$. There is an $x$ with $x,x+h$ in the long arc and $x+2h,x+3h$ in the short arc. Indeed the allowable starts form the intersection of $(0,L-h)$ and $(L+g-2h,L+g+S-3h)$, which is nonempty by these inequalities. Set $y=x+2h-1/2<x$. The original height surplus equals
$$
 [f(y+h)-f(y)]-[f(x+h)-f(x)]<0
$$
because $f'$ is strictly increasing. This proves the gap claim. The two gaps total less than $1/2$, so $S<1/4$ and both gaps have length at least $S$. In particular $L+3S\le1$. If $L\le1/3$, then $L+S\le(1+2L)/3\le5/9$. Thus $L>1/3$.

**The order-three orbit.** Whenever $0<t<L-1/3$, the points $t,t+1/3$ lie on the long arc. Their third orbit point $t+2/3$ ranges over $(2/3,L+1/3)$. If the short arc intersected that open interval, a whole interval of such translates would lie in $T$. Starting the progression at each of the three points gives three nonnegative surpluses summing to zero, which forces all three heights to coincide. Differentiating $F(t)=F(t+1/3)$ on this interval contradicts strict convexity on the long arc. The short arc therefore avoids $(2/3,L+1/3)$. Reflect across the long arc's midpoint if necessary to arrange that the short arc ends at or before $2/3$. Its right endpoint is at least $L+2S$ by the gap claim. Hence $L+2S\le2/3$ and $L+S>5/9$ imply $L>4/9$.

**A six-point obstruction.** In units of $1/12$, consider the three modular four-term progressions
$$
 (0,1,2,3),\qquad (1,3,5,7),\qquad (2,7,0,5).
$$
Every point appears equally often as an outer and an inner term in these three progressions. The three height surpluses identically sum to zero, even after any common translation. If the five grid positions indexed by $0,1,2,3,5$ are on the long arc in this ordinary order, then the surplus of the first progression is strictly positive by convexity. All six positions therefore cannot lie in $T$. For $0<t<L-5/12$ the five long-arc positions $t,t+1/12,t+2/12,t+3/12,t+5/12$ all qualify. It follows that the short arc avoids $(7/12,L+1/6)$. This is a nonempty interval since $L>4/9$.

If the short arc ends at or before $7/12$, then $L+2S\le7/12$ and $L\le1/2$ give $L+S\le13/24<5/9$. If it begins at or after $L+1/6$, then its endpoint at or before $2/3$ gives $L+S\le1/2$. Both alternatives contradict the assumed measure. This proves the universal two-arc bound.

## Verification

Lean 4.33.1 checks the classification, the height inequality and the congruence for the doubled step in units of $1/18$. The audit of the two main declarations returned only `propext`, `Classical.choice` and `Quot.sound`. A separate integer checker enumerated every ordered modular four-term progression in the selected arcs across every cyclic group of order 2 through 180. It verified 200,283 progressions, of which 192,523 lifted ordinarily and 7,760 had both outer points on the short arc. Run `python3 tools/erdos142/check_four_torus.py --max-modulus 180`. The product-shell, volume and translation steps above are written proofs. [Lean geometry](../tools/erdos142/FourTorus.lean) · [Exhaustive checker](../tools/erdos142/check_four_torus.py)

For the optimality proof Lean also checks the six-point cancellation and the final implications between the rational length inequalities. The smoothing, derivative comparison and gap arguments are given above. Run `python3 tools/erdos142/check_torus_lean.py` from the research checkout to rebuild and audit the combined three-, four- and longer-progression certificates. Use `--project` to specify the pinned formal-conjectures checkout if it is outside the default location. [Clean replay](../tools/erdos142/check_torus_lean.py)
