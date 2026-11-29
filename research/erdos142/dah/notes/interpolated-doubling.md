# Real interval packings give all-length doubling inequalities

Let $F(n)=r_k(n)$ for fixed $k\ge3$ and let $D_k=\inf_{n\ge1}F(2n)/F(n)$. We obtain the following lower bounds at every positive interval length.

| $k$ | Lower bound for $D_k$ |
| --- | ---: |
| $3$ | $1928/1651=1.1677771047\ldots$ |
| $5$ | $32/21$ |
| $7$ | $72/43$ |
| $10$ | $576/325$ |
| $11$ | $200/111$ |
| $12$ | $20/11$ |
| $13$ | $288/157$ |
| $14$ | $24/13$ |
| $15$ | $1872/1009$ |

Each listed bound also applies to longer forbidden progressions, by the same construction and inequalities at that longer length. The bound at three terms improves $7/6$. It is checked for the actual integer extremal function in Lean. The example $r_3(10)/r_3(5)=5/4$ still bounds $D_3$ above. Whether the ratio tends to two at large $n$ remains open. [Earlier uniform bounds and the five-point example](uniform-doubling.md) · [End-to-end Lean proof](../tools/erdos142/InterpolatedDoubling.lean)

## Passing between real and integer intervals

Extend $F$ to $f$ on $[0,\infty)$ by linear interpolation. For a half-open real interval of length $a$, translate it by $U$ uniform on $[0,1)$. If its translated intersection with $\mathbb Z$ has $Z$ points, then $\mathbb E F(Z)=f(a)$. Indeed $Z$ is either $\lfloor a\rfloor$ or $\lceil a\rceil$ and its mean is $a$. Applying the same translation to a partition gives $f(a+b)\le f(a)+f(b)$.

Suppose half-open intervals of lengths $a_i$ lie in a real interval of length $w$, and every real $k$-term progression in their union lies wholly within one component. On each translated integer intersection choose an extremal set independently. Their union is progression-free. For disjoint components, taking the expectation gives $f(w)\ge\sum_i f(a_i)$. In particular,
$$
 f(a+b+h)\ge f(a)+f(b)
 \qquad(a\le uh,\ b\le vh,\ u,v\ge1,\ u+v<k). \tag{1}
$$
A crossing progression has step greater than the intervening gap length $h$, so the two intervals can hold at most $u,v$ terms. For $k\ge3$ and $a\ge b$, (1) gives $f(2a+b)\ge f(a)+f(b)$.

For a prime $p$ and $P=p^t\le k$, $t\ge1$, we also have
$$
 f(px)\ge p(1-1/P) f(x)\qquad(x\ge0). \tag{2}
$$
At an integer host length $w$, independently fill the $p$ residue classes with extremal sets of their respective lengths. The total is $p f(w/p)$. Remove the least occupied class modulo $P$. Every progression whose step is prime to $p$ would meet this class. A progression of step divisible by $p$ would contradict the choice within a single original class. Thus $F(w)\ge p(1-1/P)f(w/p)$. Both sides of the interpolated inequality in $w$ are affine between successive integers since the breakpoints on the right are multiples of $p$. This proves (2).

## A formula for each odd prime

If $p\le k$ is an odd prime, write $m=(p-1)/2$. In a host of real length $X$, keep two intervals of widths $a=X/2-X/p^2$, $b=X/2-X/p$, with gap $h=X/p+X/p^2$. Both widths are at most $mh$, since $p^2-2\le p^2-1$. Equation (1) gives $f(X)\ge f(a)+f(b)$. Subadditivity and (2) give
$$
 2f(X/2)\le f(X)+f(X/p)+f(X/p^2)
 \le f(X)\big(1+(p-1)^{-1}+(p-1)^{-2}\big).
$$
Consequently $D_k\ge 2(p-1)^2/(p^2-p+1)$. If $k\ge p+1$, use widths $X/2,X/2-X/p$ and gap $X/p$. Their slot counts $(p+1)/2,(p-1)/2$ sum to $p<k$. This gives $D_k\ge2(p-1)/p$.

## Finite weighted sums for three, ten and fifteen terms

At grid size $n$ set $g(i)=f(iX/n)$. Use nonnegativity of the following four expressions.

* Monotonicity gives $g(i)-g(i-1)$.
* Partition gives $g(i)+g(j)-g(i+j)$.
* For positive integers $u,v$ with $u+v=k-1$, put $h=\max(\lceil i/u\rceil,\lceil j/v\rceil)$. Equation (1) gives $g(i+j+h)-g(i)-g(j)$.
* Equation (2) gives $P g(pi)-p(P-1)g(i)$.

At $k=3,n=360$, the 86 weighted expressions sum to $4953g(720)-5784g(360)$. At $k=10,n=150$ the 15 expressions give $2275g(300)-4032g(150)$. At $k=15,n=90$ the 18 expressions give $13117g(180)-24336g(90)$. All coefficients are nonnegative integers and every other grid value cancels. The three certificates were found by linear programming and replay with integer arithmetic. They hold for every $X>0$, including integer lengths smaller than the grid size. [Coefficients](../tools/erdos142/doubling-inequalities.json) · [Python checker](../tools/erdos142/check_interpolated_doubling.py)

For the three-term kernel proof the interpolated quantity is represented directly by $\sum_{t=0}^{359}F(\lfloor(iX+t)/360\rfloor)$ for integer $X$. Splitting an interval rotates the offset $t$ modulo 360 before counting the second interval. In a gap packing each component width in integer points is at most the integer gap plus one. The proof applies the integer packing theorem at each offset, sums, and checks the 86 weighted inequalities over the rationals. The public conclusion holds for every $k\ge3$ and every integer $X\ge0$. [Base packing theorem](../tools/erdos142/Doubling.lean) · [Interpolated theorem](../tools/erdos142/InterpolatedDoubling.lean)

Run `python3 tools/erdos142/check_interpolated_doubling.py` to check all coefficients and 22,048 finite shift-averaging comparisons. To replay Lean in the event's pinned formal-conjectures checkout, set `src` to the absolute path of `tools/erdos142` from this research tree. The following places the compiled dependency in a temporary directory.

~~~sh
out=$(mktemp -d)
lake env lean -DwarningAsError=true --root="$src" -o "$out/Doubling.olean" "$src/Doubling.lean"
LEAN_PATH="$out:$(lake env printenv LEAN_PATH)" "$(lake env which lean)" -DwarningAsError=true --root="$src" "$src/InterpolatedDoubling.lean"
~~~
