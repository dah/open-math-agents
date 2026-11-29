# Sharp circle measures with two linear charts

Let $b,M$ be positive integers and work on the circle of circumference $bM$. For each $c\bmod b$ keep one open interval
$$
 I_c=(cM+a_c,(c+1)M-d_{c+1}),\qquad a_c,d_c\ge0,
 \qquad u(x)=\{x/M\}.
$$
A profile works at length $k$ if the $u$-coordinates of every $k$-term progression in the union form a real arithmetic progression. Its common difference $v$ then satisfies $v\equiv bh\bmod1$ for the original step $h$ in normalized circle units. Shorter certificates work at every greater length by overlapping windows.

For $b=2$ the largest possible normalized measures are as follows. The upper bounds allow arbitrary real gaps. The witnesses give integer gaps in units of the indicated $M$. The result concerns this specified coordinate $u$. A four-term square-height inequality without the linear-lift requirement permits measure $5/9$. [Four-term square-height construction](four-torus-lower-bound.md)

| $k$ | Maximum | $M$ | $a_0,a_1$ | $d_0,d_1$ |
| ---: | ---: | ---: | --- | --- |
| 3, 4 | $1/2$ | 2 | 0, 0 | 1, 1 |
| 5 | $7/12$ | 6 | 0, 0 | 3, 2 |
| 6 | $3/5$ | 15 | 3, 0 | 5, 4 |
| 7 | $9/14$ | 14 | 2, 0 | 5, 3 |
| 8 | $31/48$ | 24 | 4, 0 | 8, 5 |
| $k\ge9$ | $2/3$ | 6 | 1, 0 | 2, 1 |

A pinned four-term count also proves that $1/2$ is sharp for arbitrary measurable linear lifts at four terms, for every multiplier. [Universal four-term obstruction](pinned-four.md)

At three terms $1/2$ also bounds the measure for arbitrary measurable domains and coordinates with a fixed nonzero multiplier $q$ of the original step. Take an odd prime $p$ not dividing $q$. Any subset of a translate of the $p$-grid with more than $(p+1)/2$ points makes each point the midpoint of two distinct points in the subset, by reflection. At the point where $u$ is largest the lifted arithmetic progression through that midpoint must have zero common difference. The nonzero grid step multiplied by $q$ cannot be zero. Average over translates and let $p$ tend to infinity. At $b=2$ and $k\ge9$ the upper bound $2/3$ follows from the order-three orbit. Measure greater than $2/3$ contains all three points of such an orbit. Overlapping windows force its lifted step to be constant around the orbit and hence zero, contradicting the multiplier $2$. [General finite-grid obstructions](midpoint-block-obstruction.md)

## Certifying the witnesses

Lift the progression to $x+jh$ on the line, in circumference units, and write $c_j=\lfloor(x+jh)/M\rfloor$. The condition is exactly that $c_j$ be affine in $j$. By reversal it suffices to consider $0\le h\le bM/2$. For a given step the boundaries between starting intervals are $e-jh\bmod bM$, where $e$ runs over every interval endpoint. The checker includes the seam zero as well. Their circular order is constant until
$$
 (j-i)h\equiv e-e'\pmod {bM},\qquad 1\le j-i<k.
$$
Test a rational mediant in every open step interval between consecutive critical values. Sweep the starting intervals by their integer-scaled endpoints, tracking how many progression terms belong to the domain. At every cell with all $k$ terms in the domain, check the second differences of the chart indices directly. A surviving progression is interior to every one of its open chart intervals. Any violation therefore persists on an open neighborhood of starts and steps, so the open-cell tests also settle boundary steps and starts. The verifier uses integer arithmetic for each sweep. A second check builds every feasible chart word successively. At each pair of indices it intersects the rational lower and upper bounds on the step obtained by eliminating the start. It obtains four affine words over the slope ranges for each two-chart profile, and 36 for each six-chart profile. [Checker including all endpoints and profiles](../tools/erdos142/check_linear_gap_profiles.py)

## Certifying maximality for two charts

Normalize $M=1$. It suffices to consider candidate measure exceeding the proposed maximum. Both intervals must then be nonempty since each has length at most one. Translate both intervals to the left by the smaller of their two right-of-seam gaps, adjusting the left-of-seam gaps upward equally. The chart indices of every included point are preserved under this translation, and $u$ changes by the same constant. Exchange the two charts if necessary. We can now take $a_0=A,\ a_1=0,\ d_0=B,\ d_1=C$; the measure is $1-(A+B+C)/2$.

For $0<h<1$, chart indices have increments zero or one. A word of indices $c_0,\ldots,c_{k-1}$ occurs iff the open start intervals
$$
 (c_j+a_{c_j}-jh,\ c_j+1-d_{c_j+1}-jh)
$$
have common intersection. Subscripts on gaps are read modulo two. When both chart intervals are nonempty, this is equivalent to imposing, for all $i<j$,
$$
 \frac{c_j-c_i-1+a_{c_j}+d_{c_i+1}}{j-i}< h <
 \frac{c_j-c_i+1-a_{c_i}-d_{c_j+1}}{j-i}.
$$
Thus every lower bound, including zero, must be strictly smaller than every upper bound, including one. For each word this gives finitely many conditions $uA+vB+wC<H$ with nonnegative integer coefficients. Every selected word is strictly feasible at zero gaps, so $H>0$.

At each $3\le k\le8$, let $P$ be twice one minus the corresponding maximum in the table, i.e. $P=2(1-s)$. On the closed triangle $A+B+C=P$ intersect the **weak** inequalities for each of the mixed-increment words listed in the checker. These closed polygons cover the triangle. The calculation substitutes $C=P-A-B$, clips convex rational polygons successively by each half-plane, and subtracts every covered polygon. The remaining area is exactly zero. A finite union of closed polygons is closed and every relatively open neighborhood in this triangle has positive area, so the cover includes its boundary. There are respectively 1, 4, 5, 6, 5, 5 words. The test recomputes all half-planes from the displayed inequalities and requires no optimization solver. For a smaller positive gap budget dilate $(A,B,C)$ to this triangle and take a covering word. Scaling back makes every inequality strict because $H>0$. The zero budget is strictly feasible directly. The resulting mixed chart word is an actual failure, proving maximality. [Words and rational polygon certificate](../tools/erdos142/check_linear_gap_profiles.py)

## Six charts and ordinary integer progressions

The following profiles with $b=6,M=24$ pass the real-circle sweep. The columns give witnesses for the stated measures. Maximality with six charts is open.

| $k$ | Measure | $a$ | $d$ |
| ---: | ---: | --- | --- |
| 12 | $49/72$ | 9,2,5,2,5,2 | 7,2,3,1,7,1 |
| 14 | $25/36$ | 8,0,4,4,5,0 | 8,8,0,1,2,4 |
| 15 | $101/144$ | 8,0,6,4,5,0 | 7,6,0,0,2,5 |
| 16 | $17/24$ | 9,0,0,3,6,4 | 6,8,3,2,1,0 |

For fixed $k$ let $n=\lceil\log_2 k\rceil$. The ordinary extremal number satisfies
$$
 r_k(N)\gg_k N(\log N)^{1/(2n)}
  \exp[-C_k(\log N)^{1/n}].
$$
For the measures $s_1,s_2,\ldots$ used in successive stages the exact coefficient is $n(2^{n-1}\prod_D\log(1/s_D))^{1/n}$. The table gives rounded values. At sixteen terms the last two stages must carry the alternating component between them. [Ordinary transfer and optimization](polynomial-circle-lifts.md#optimizing-all-stages) · [Alternating term in the terminal shell](parity-terminal-shell.md) · [Transfer between two stages](parity-stage-transfer.md)

| $k$ | $s_1$ | $s_2$ | $s_4$ | $C_k$ |
| ---: | ---: | ---: | ---: | ---: |
| 5 | $7/12$ | $1/4$ | | 4.32137265 |
| 6 | $3/5$ | $1/4$ | | 4.24473545 |
| 7 | $9/14$ | $1/4$ | | 4.04432182 |
| 8 | $31/48$ | $1/3$ | | 3.72952932 |
| 9–11 | $2/3$ | $19/72$ | $1/16$ | 7.44195076 |
| 12–13 | $49/72$ | $13/48$ | $1/16$ | 7.30940891 |
| 14 | $25/36$ | $7/24$ | $1/10$ | 6.78451415 |
| 15 | $101/144$ | $7/24$ | $1/10$ | 6.73774913 |
| 16 | $17/24$ | $1/3$ | $1/11$ | 6.56758521 |

Run the deterministic verifier with the command below. The four six-chart profiles respectively require 315085, 484185, 592413 and 676851 open starting cells across all step intervals. The procedure also checks every upper certificate in the two-chart table and computes the integer coefficients. [Python verifier](../tools/erdos142/check_linear_gap_profiles.py)

~~~sh
python3 tools/erdos142/check_linear_gap_profiles.py
~~~
