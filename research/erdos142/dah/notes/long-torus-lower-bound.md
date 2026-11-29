# A lower bound for every fixed progression length at least five

Allowing different gaps on opposite sides of a chart gives sharp two-chart measures and stronger fixed-length coefficients. [Exact two-chart bounds and six-chart examples](asymmetric-linear-charts.md)

28 November 2026. Write $n=\lceil\log_2 k\rceil$ for fixed $k\ge5$, and use natural logarithms elsewhere. Then

$$
 r_k(N)\gg_k N(\log N)^{1/(2n)}
 \exp\!\left[-C_n(5/9)(\log N)^{1/n}\right],
 \qquad
 C_n(s)=n\,2^{(n-1)/2}(\log 2)^{(n-2)/n}(\log(1/s))^{1/n}.
$$

O'Bryant's Theorem 1 at degree one gives $C_n(1/2)$. Our change is to the first step in his induction. For $5\le k\le8$ the five-point lift lowers the coefficient from $4.699319$ to $4.448016$. Two intervals placed differently give the stronger constants in the table. The resulting constructions are lower bounds for the ordinary integer extremal function. Their ratios to $r_k(N)$ are unknown. [O'Bryant, Theorem 1 and Proposition 2](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59)

| Fixed length | Circle measure $s$ | Exponent coefficient $C_n(s)$ |
| --- | ---: | ---: |
| 5 or 6 | $4/7$ | 4.375789 |
| 7 or 8 | $9/14$ | 4.044322 |
| 9 through 16 | $2/3$ | 7.516334 |

The $2/3$ construction also works for every $k\ge9$. For sufficiently large fixed $k$, a separate construction below gives measures tending to one as $k$ increases.

Lifting polynomials of higher degree at the inner stages also improves the dependence on $k$. The coefficient then satisfies $C_k\le k^{9/20+o(1)}$ as $k\to\infty$. [Construction on two circle grids](polynomial-circle-lifts.md)

## Five points in the two arcs

Take the open arcs of radii $1/6,1/9$ about $0,1/2$ as in the four-term construction. Write $u(t)$ for signed displacement from the center of the arc containing $t$. For four points the arc labels either repeat with period two and the displacements form a real arithmetic progression, or the labels read $1001$ with $1$ denoting the shorter arc. For five points, an exceptional first window forces the second and fourth points to have different labels. An ordinary second window requires those labels to coincide, and an exceptional second window would start with $1$ where the first window has $0$. Reversing the order rules out an exceptional last window. Therefore both windows lift. Sliding consecutive windows of length five shows that the displacements in any length-$k$ progression form one real arithmetic progression. Its step $v$ satisfies $2v\equiv 2h\pmod1$ for the original modular step $h$. [Four-point classification](four-torus-lower-bound.md) · [Lean proof of the five-point lift](../tools/erdos142/FourTorus.lean)

## From a circle lift to integer sets

More generally, suppose $T\subset\mathbb T$ is measurable of measure $s>0$, and $u:T\to[-1,1]$ is measurable. Suppose that for every $k$-term modular progression of step $h$ in $T$ the $u$-coordinates form an ordinary arithmetic progression of step $v$, with $pv\equiv qh\pmod1$ for fixed nonzero integers $p,q$. The two arcs just proved satisfy this with $p=q=2$.

Write $r_{k,2}(M)$ for the largest size of $B\subset[1,M]$ containing no sequence $P(0),\ldots,P(k-1)$ of a nonconstant real polynomial of degree at most two. The values may repeat and the coefficients may be nonintegral. For all integers $N,d\ge1$, put

$$
 K=16(1+p^2),\qquad M=\left\lceil K N^{2/d}/\sqrt d\right\rceil,\qquad \tau=\sqrt d/M.
$$

We claim the following finite inequality, where $c=3/448$ suffices.

$$
 \frac{r_k(N)}{N}\ge c\,s^d\frac{r_{k,2}(M)}{M}.
$$

Choose $B$ attaining the maximum. Under normalized uniform measure on $T^d$, the sum $H(x)=\sum_i u(x_i)^2$ has variance at most $d$. At least three quarters of the mass lies in an interval $J=[a,b]$ of length $4\sqrt d$ by Chebyshev. For a common offset $z$ keep those $x\in T^d$ with $H(x)\in z+\tau(B+(-1/32,1/32))$. Average over $z\in[a-2\sqrt d,b+\sqrt d]$. For each $x$ with $H(x)\in J$ the acceptable offsets consist of $|B|$ disjoint intervals of length $\tau/16$ inside the averaging interval. Some $z$ therefore gives a set $S$ of ambient torus measure at least $c s^d |B|/M$.

For a progression in $S$, the lifted coordinate vectors are $U_j=U_0+jv$ for $v\in\mathbb R^d$. The heights $H_j=\|U_j\|_2^2$ are quadratic, with second difference $2\|v\|_2^2$. Write $H_j=z+\tau(b_j+e_j)$ with $b_j\in B$ and $|e_j|<1/32$. Every third difference of $b_j$ is an integer of absolute value strictly less than $8/32$, so it vanishes. Newton interpolation makes $b_j$ a polynomial in $j$ of degree at most two. The defining property of $B$ then forces it to be constant. Taking the second difference gives $2\|v\|_2^2<\tau/8$. Consequently the torus Euclidean norm of the modular step after multiplication by $q$ is less than $|p|\sqrt{\tau}/4$.

For uniform $\theta\in\mathbb T^d$, each $qj\theta$ is uniform for $1\le j\le N$. The unit Euclidean ball has volume at most $(2\pi\mathrm e/d)^{d/2}$, and the volume of a torus ball is at most that of its Euclidean preimage ball centered at zero. The union bound shows that the chance of any of these multiples lying within $|p|\sqrt{\tau}/4$ of zero is at most

$$
 N\left(\frac{|p|\sqrt{2\pi\mathrm e}}{4\sqrt{M\sqrt d}}\right)^d
 \le \left(\frac{|p|\sqrt{2\pi\mathrm e}}{4\sqrt K}\right)^d<1.
$$

Fix a direction avoiding them all. For uniform $w\in\mathbb T^d$, the expected size of $\{i\in[1,N]:w+i\theta\in S\}$ is $N\mu(S)$. Each such index set is $k$-term-free by the step estimate, proving the finite inequality.

## Optimizing the dimension

Set $r=n-1=\lceil\log_2(k/2)\rceil\ge2$. In natural-log units O'Bryant's degree-two theorem gives

$$
 \frac{r_{k,2}(M)}M\gg_k(\log M)^{1/(2r)}
 \exp[-B(\log M)^{1/r}],\qquad
 B=r\,2^{(r-1)/2}(2\log2)^{(r-1)/r}.
$$

With $L=\log N$ and $a=\log(1/s)>0$, take $d$ nearest to $(2L(B/(ra))^r)^{1/(r+1)}$. This minimizes $ad+B(2L/d)^{1/r}$ before rounding. The value at the minimum is $(r+1)ad=C_n(s)L^{1/n}$. Rounding changes it by $O_k(1/d)$ for each fixed construction. Here $\log M=2L/d-\tfrac12\log d+O_k(1)$, which is at most $2L/d$ for all sufficiently large $N$ and asymptotic to $2L/d$. Thus $(\log M)^{1/(2r)}\asymp_k L^{1/(2n)}$. Substitution proves the asserted lower bound for $s=5/9$, and likewise for every other fixed construction meeting the lift hypotheses. [O'Bryant, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59)

## Three interval certificates over the real circle

Use a circle of circumference $2m$ and delete closed gaps of radii $a,b$ about $0,m$. Number the remaining open intervals on the universal cover by integers $i$. With $g_i=a$ for even $i$ and $g_i=b$ for odd $i$, interval $i$ is

$$
 I_i=(im+g_i,(i+1)m-g_{i+1}).
$$

The union has normalized measure $1-(a+b)/m$. Use the coordinate $u(t)=\{t/m\}-1/2$, so ordinary differences represent the doubled modular step on the normalized circle. Every progression whose interval indices form an ordinary progression lifts. For $(m,a,b,k)=(7,2,1,5),(28,7,3,7),(12,3,1,9)$ all progressions lift. By taking overlapping windows each certificate extends to all longer lengths.

Here is a finite test over exact rational numbers that covers every real start and step. Reverse a progression if needed so its step $h$ lies in $[0,m]$; at the two endpoints the indices already form a progression. Take $0<h<m$ and translate the first index by an even integer to make it $0$ or $1$. Each later index is the preceding index or its successor. For a proposed index sequence $c_0,\ldots,c_{j-1}$ write $(l_i,r_i)=I_{c_i}$. It is feasible precisely when

$$
 \max\!\left(0,\max_{s<t}\frac{l_t-r_s}{t-s}\right)
 <
 \min\!\left(m,\min_{s<t}\frac{r_t-l_s}{t-s}\right).
$$

Indeed for any step strictly between these bounds the open intervals $(l_i-ih,r_i-ih)$ have a common point, and such a point is exactly an allowable start. Initialize at each of the two first indices, append each of the two allowed indices, and discard a prefix precisely when this inequality fails. The counts of feasible index sequences whose increments are not constant are as follows. The four feasible constant-increment words at every length at least three consist of two first indices and two increments.

| $(m,a,b)$ | Length 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $(7,2,1)$ | 2 | 1 | 0 | | | | |
| $(28,7,3)$ | 4 | 6 | 4 | 2 | 0 | | |
| $(12,3,1)$ | 4 | 6 | 6 | 4 | 2 | 1 | 0 |

The test uses strict inequalities for the open intervals and has no numerical tolerance. Its last mixed witnesses have $(x,h)=(3,8/3),(10,36/5),(4,16/7)$ respectively in the stated units. Each certifies that its particular pair of intervals fails to lift at the immediately preceding length. Run `python3 tools/erdos142/check_interval_lifts.py`. A separate Lean proof derives the allowed chart moves directly from real inequalities, checks the interval certificates in the kernel, and proves constant increments for every actual real progression in each of the three domains. Its declaration `Erdos142Interval.real_lift` uses only `propext`, `Classical.choice` and `Quot.sound`. An independent mixed integer/real Z3 formulation obtained SAT at the preceding lengths and UNSAT at all three stated lengths. [Exact interval checker](../tools/erdos142/check_interval_lifts.py) · [Universal real theorem](../tools/erdos142/IntervalLifts.lean)

The $2/3$ example attains the largest possible measure for any lifting construction with $q=2$. More generally, if a positive integer $m$ does not divide $q$, then $s\le1-1/m$. Otherwise the complements of $m$ translates by $j/m$ have combined measure less than one, and $T$ contains a complete orbit of adding $1/m$. Applying the lift to overlapping windows around that periodic orbit forces the lifted coordinates to form an arithmetic progression that returns to its starting value. Its step is zero, which would imply $q/m\equiv0\pmod1$.

## Circle sets whose measure tends to one with $k$

There is another family to which the same finite inequality applies. Take an integer $2\le Q<k$, and define

$$
 q=\operatorname{lcm}(1,\ldots,Q),\quad
 \gamma=\frac1{Q+1},\quad
 D=\min_{1\le b\le Q} b\left\lfloor\frac{k-1}{b}\right\rfloor,\quad
 \delta=\frac{q(1-\gamma)}D .
$$

Use the construction when $\delta<1$. Remove a closed interval of length $\gamma$ from the circle. From what remains remove the inverse image under $t\mapsto qt$ of a closed interval of length $\delta$ centered at a phase $\alpha$. Averaging over $\alpha$ gives a choice for which the remaining set $T$ has measure at least $(1-\gamma)(1-\delta)$. We can also specify the phase and count the overlapping intervals directly.

Suppose $x,x+h,\ldots,x+(k-1)h$ all lie in $T$. Among $0,h,\ldots,Qh$ two points are at circular distance at most $1/(Q+1)$ by the gap principle, with coincidences allowed. Thus there is a $1\le b\le Q$ with $\beta=\|bh\|_{\mathbb T}\le\gamma$. If $\beta>0$, consider the subsequence of $m+1$ points of step $bh$, with $m=\lfloor(k-1)/b\rfloor$. If $m\ge\lfloor1/\beta\rfloor$, its first $\lfloor1/\beta\rfloor+1$ points already have all circular gaps at most $\beta$. This contradicts avoidance of a closed interval of length $\gamma\ge\beta$. Hence $m\beta<1$ and the gaps of the subsequence are $\beta$ and $1-m\beta$. The latter must strictly exceed $\gamma$, giving $m\beta<1-\gamma$. This inequality also holds at $\beta=0$. Consequently

$$
 \|qh\|_{\mathbb T}\le(q/b)\beta<\frac{q(1-\gamma)}{bm}\le\delta.
$$

Take $u(t)=\{qt-\alpha\}-1/2$. The consecutive $u$-coordinates have the same difference as the signed representative of $qh$ since a crossing of the cut would require an increment of absolute value at least $\delta$. More explicitly, all fractional parts lie in $(\delta/2,1-\delta/2)$. A difference congruent to that representative but different from it has absolute value at least $1-\|qh\|>1-\delta$, exceeding the length of this interval. This verifies the lift hypotheses with $p=1$.

For example, choose $Q=q=2$, put the two interval centers at zero, and take $k\ge9$. Then $D=2\lfloor(k-1)/2\rfloor$, and the inverse image consists of two intervals of length $\delta/2$. The interval centered at zero is contained in the first removed interval; the interval at $1/2$ is disjoint from it. The resulting measure is

$$
 s=\frac23-\frac{1}{3\lfloor(k-1)/2\rfloor}.
$$

Already $s=7/12$ for $k=9,10$, and it exceeds $5/9$ for every $k\ge9$. For arbitrarily long progressions take $Q$ to be the largest power of two at most $(\log k)/(2\log4)$. Then $q\le4^Q\le\sqrt k$. Indeed $\operatorname{lcm}(1,\ldots,2m)/\operatorname{lcm}(1,\ldots,m)$ divides $\binom{2m}m$: each prime power in $(m,2m]$ contributes one new factor of its prime, and that prime divides the binomial coefficient by its factorial valuation. Induction over powers of two gives the bound. Since $D\ge k-Q$, the resulting measures satisfy $s_k\ge1-O(1/\log k)$ as $k\to\infty$. At each fixed $k$ these sets give the bound above with coefficient $C_n(s_k)$ whenever their measure improves the two-arc choice.

A random deletion on a finer grid improves the measure estimate to $s_k\ge1-O(k^{-1/2})$. Writing $n=\lceil\log_2 k\rceil$, the ratio to O’Bryant’s coefficient is $(\log(1/s_k)/\log2)^{1/n}\le 2^{-1/2+o(1)}$ as $k\to\infty$. Thus the gain in the coefficient remains a fixed proportion for large fixed lengths. The integer bound still takes $N\to\infty$ at each fixed $k$. [Proof via distinct cells](arbitrary-sets.md#deleting-cells-to-lift-long-progressions)

## Verification

Lean 4.33.1 checked the five-point lifting theorem with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Independently, an exact integer computation checked all 342,293 ordered five-term progressions in the two arcs on every cyclic grid of orders 2 through 240, including zero steps. All lifted. The four-term count on the same grids was 474,589, including 18,530 exceptional windows. Run `python3 tools/erdos142/check_four_torus.py --max-modulus 240`. The transference and optimization arguments above are written proofs. [Exact checker](../tools/erdos142/check_four_torus.py)
