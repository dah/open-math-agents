# A sharp pinned four-term count and the limit of linear circle lifts

A four-term progression cannot be lifted to a nonconstant real arithmetic progression on every occurrence in a measurable circle domain of measure greater than $1/2$. This holds for every choice of the domain, real coordinate and fixed nonzero multiplier of the original step. The bound is attained by ordinary representatives on the open half-circle. It explains why a four-term integer construction reaching circle measure $5/9$ needs a height that can handle non-affine progressions. [Four-term integer construction](four-torus-lower-bound.md) · [Earlier bound for two specified linear charts](asymmetric-linear-charts.md)

More quantitatively, write $s$ for the domain measure. With normalized Haar measure on the starting point and step, the measure of four-term progressions in the domain that fail such a lift is at least
$$
 (s-1/2)_+^2+2(s-3/4)_+^2,\qquad y_+=\max(y,0).
$$
The proof uses a sharp pointwise count that also holds for fractional weights.

## The count at a specified point

On a compact abelian group where doubling is surjective, let $0\le f\le1$ be measurable and put $s=\int f$. For any $x$ define
$$
 P_f(x)=\int f(x-h)f(x+h)f(x+2h)\,dh.
$$
Then
$$
 P_f(x)\ \ge\ \Psi(s):=\max(0,s-1/2,3s-2).                         \tag{1}
$$
For a set with indicator $f$ and a pin $x$ in the set, these are the steps of four-term progressions with $x$ second.

Write $a=f(x+h), b=f(x-h), c=f(x+2h), d=f(x-2h)$. For four numbers in $[0,1]$,
$$
 ab(c+d)\ \ge\ a+b-1+(1-a)(1-b)-(1-c)(1-d).
$$
The right side is $ab-(1-c)(1-d)$. When $c+d\le1$ use $ab(1-c-d)\le1-c-d\le(1-c)(1-d)$. When $c+d\ge1$ the desired inequality follows directly from nonnegativity. Integrating, the last two terms cancel by Haar invariance under doubling, and the left side is $2P_f(x)$ by reflection. This gives $P_f(x)\ge s-1/2$. Also $abc\ge a+b+c-2$ for three unit-interval weights. Integration gives the other linear piece of (1).

For an elementary set proof at the half threshold, consider the pairs $x\pm h$. The difference between the masses of full and empty pairs, counting both orientations, is $2s-1$. If the full pair at $h$ allows neither orientation to extend to a four-term progression with $x$ inside, the pair $x\pm2h$ is empty. Reflection and doubling preserve the direction measure. At density above one half too many pairs are full for all of them to fail.

In a finite abelian group of odd order $m$ omit $h=0$. For a set containing $x$ let $r=|A|-1$ and $n=m-1$. Applying the weighted proof to the $n$ nonzero directions, which reflection and doubling permute, gives the integer lower bound
$$
 \#\{h\ne0:x-h,x+h,x+2h\in A\}\ \ge\ \max(0,r-n/2,3r-2n).          \tag{2}
$$
In particular for every odd $m$ a set of more than $(m+1)/2$ points contains a nonzero four-term progression through **each** of its points as an internal point. At order divisible by three an endpoint may repeat. The three-point and four-point windows in the circle application are distinct for almost every step.

## Sharpness of the pinned count

In the additive group $\mathbb F_5^d$ take $x=0$. Partition the nonzero points into the $n/4$ lines through zero, with zero omitted. A line with at most two selected points allows zero pinned orientations, three points give one, and four give four. Choose up to two points on each line first, then third points on all lines, and finally fourth points. This attains (2) at every cardinality and in every positive dimension.

On the circle the infimum for the pinned count is also exactly $\Psi(s)$ at every density. By translation take $x=0$. For $s\le1/2$ select at most one side of each reflected pair. For $s>1/2$ put $b=2s-1$. Choose a symmetric measurable set $F=-F$ of measure $b$, take both sides of every pair in $F$, and take just its positive representative in $(0,1/2)$ on every remaining pair. Singleton points can be adjusted to include the pin. The resulting set has measure $s$ and its pinned count is
$$
 \tfrac12\bigl(b+\mu(F\cap D^{-1}F)\bigr),\qquad D(h)=2h.
$$
To make the overlap small, use the binary digits of a uniform point $h$. A marker occurs when the next $L$ digits are identical. Let $\tau(h)$ be the first marker position counting from zero. It is finite almost surely, as disjoint blocks of $L$ digits are independent. The set $J_L=\{h:\tau(h)\text{ is odd}\}$ is symmetric up to null sets, since reflection complements all digits. If $\tau(h)>0$, then $\tau(Dh)=\tau(h)-1$. Hence $J_L$ and $D^{-1}J_L$ are disjoint up to null sets, and together they have measure at least $1-2^{1-L}$. Each has measure approaching $1/2$ from below.

For $b<1/2$ take a symmetric subset of some $J_L$ of measure $b$. The overlap vanishes. For $b>1/2$ make the complement of $F$ such a set of measure $1-b$. The overlap then has measure $2b-1$. For $b=1/2$ enlarge $J_L$ symmetrically to measure $1/2$. Its overlap tends to zero since both added sets have measure at most $1/2-\mu(J_L)$. This realizes the claimed infimum in all three regimes. Rank-based integration below uses only the lower bound (1).

## From a pinned count to a lift obstruction

Let $T$ be a measurable circle set and $u:T\to\mathbb R$ a measurable coordinate. A successful lift of $(a,a+h,a+2h,a+3h)$ requires the four $u$-values to be a real arithmetic progression of common difference $v$ with $p v\equiv qh\bmod1$ for fixed nonzero integers $p,q$. Except at the finitely many steps with $qh=0$, success requires the values to be strictly monotone. In particular both extremes occur at endpoints.

Order $T$ by increasing $u$ and break ties by the representative of the circle point in $[0,1)$. For $x\in T$ let $T_x$ consist of all points ranked at most $x$, and let $t(x)=\mu(T_x)$. With respect to unnormalized measure on $T$, $t(x)$ is uniform on $[0,s]$. Indeed the cumulative distribution of $u$ fills this interval outside the jumps at its atoms. At each atom the coordinate used to break ties has a continuous distribution on that level, and its cumulative mass fills that jump uniformly.

With $x$ the second term, (1) applied to $T_x$ counts at least $\Psi(t(x))$ of steps for which $x$ is the highest ranked term. For almost every step the four points are distinct. This internal maximum rules out a nonconstant real affine lift, also when some values of $u$ tie. Integrating gives at least $\int_0^s\Psi(t)\,dt$ of failures. Reversing the progression puts its unique highest ranked term at position three and gives the same measure of disjoint failures. Twice the integral is the bound displayed at the start.

On an odd cyclic grid the sharp maximum size with the standard representative coordinate that lifts all four-term progressions is $(m+1)/2$. At a highest representative any internally pinned nonzero progression would contradict strict monotonicity. Conversely, on the integers $0,\ldots,(m-1)/2$ the sums in every adjacent midpoint congruence have representatives between zero and $m-1$ inclusive, so each equality holds over the integers.

## Verification

Lean 4.33.1 checks the two scalar inequalities and their full finite weighted sum for any pair of commuting permutations representing reflection and doubling, with reflection involutive. The axiom report lists propositional extensionality, classical choice and quotient soundness. The circle, sharpness and rank-integration arguments are written proofs. [Lean declarations](../tools/erdos142/PinnedFour.lean)

Run the command below for exhaustive checks of 1,398,100 indicator configurations at every odd order from 3 through 21, plus 66,429 three-valued weight configurations at odd orders through 11. The verifier tests construction (2) at all 780 cardinalities across dimensions one through four over $\mathbb F_5$. It also checks the global rank bound directly against every subset on the cycles of orders 5, 7, 11 and 13. The computations are deterministic. [Integer verifier](../tools/erdos142/check_pinned_four.py)

~~~sh
python3 tools/erdos142/check_pinned_four.py
~~~
