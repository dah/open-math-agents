# Sumsets of progression-free sets and the inverse interval problem

Fix an integer $k\ge3$. Write $r_k(N)$ for the largest size of an ordinary $k$-progression-free subset of $[0,N)\cap\mathbb Z$. Let $b_k(n)$ be the least interval length supporting such a set of size $n$. Freiman asked how small the sumset $A+A$ can be for an $n$-point three-term-free set of integers. For any $k$ denote the corresponding minimum by $\sigma_k(n)$. Then for every $n\ge1$,

$$
 \frac{b_k(n)}{12}\le \sigma_k(n)\le 2b_k(n)-1,\qquad
 \sigma_k(n)\ge \frac{n^2}{8r_k(n)}.                         \tag{1}
$$

The first comparison determines the minimum sumset size to within absolute factors at every cardinality in terms of the inverse of $r_k$. In the second comparison the power of $n/r_k(n)$ in the lower bound for $\sigma_k(n)/n$ is one. Ruzsa proved a fourth-power-root bound for both $A+A$ and $A-A$. Schoen proved a bound for their product $|A+A||A-A|^2$. The proof below uses only the distinct sums available to the two endpoints of a midpoint equation. [Freiman's question, §4.3](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=15) · [Schoen, introduction and Theorems 1–3](https://link.springer.com/article/10.1007/s11139-025-01157-9)

## Projecting the endpoints of each midpoint equation

Let $A$ be any nonempty finite integer set, put $n=|A|$, $S=A+A$ and $s=|S|$. For every positive integer $M$ there exist a map $\phi:A\to\mathbb Z/M$ and a subset $Y\subseteq A$ of size at least $n(1-2(s-1)/M)$ with the following property. For every $z\in Y$ and **all** $x,y\in A$,

$$
  \phi(x)+\phi(y)=2\phi(z)\quad\Longrightarrow\quad x+y=2z.  \tag{2}
$$

Choose a prime $p>\max\{2\operatorname{diam}(A),M,2\}$. Take uniform independent $u\in\mathbb F_p^\times$ and $v\in\mathbb F_p$. Write $g(x)$ for the integer in $[0,p)$ representing $ux+v$, and reduce $g(x)$ modulo $M$ to get $\phi(x)$. Fix $z\in A$ and condition on $g(z)=b$. Each nonzero $u$ still has the same probability since exactly one $v$ works for each $u$. For $t\in S\setminus\{2z\}$, $t-2z$ is nonzero modulo $p$, so $u(t-2z)$ is uniform on $\mathbb F_p^\times$ under this conditioning.

If $x+y=t$ and $\phi(x)+\phi(y)=2\phi(z)$, then the integer $g(x)+g(y)-2b$ is a multiple of $M$ in $[-2b,2(p-1-b)]$. Its residue modulo $p$ is $u(t-2z)\ne0$. The number of nonzero multiples in the interval is

$$
  \left\lfloor\frac{2b}{M}\right\rfloor+
  \left\lfloor\frac{2(p-1-b)}{M}\right\rfloor\le\frac{2(p-1)}{M}.
$$

All representations of $t$ use the same residue $u(t-2z)$. The conditional probability of a false midpoint from this sum is at most $2/M$. Summing over $s-1$ possible sums gives a failure probability at most $2(s-1)/M$ for each $z$. Take all the good centers as $Y$ and average over $(u,v)$.

For $z\in Y$, equality $\phi(x)=\phi(z)$ implies $x=z$ by (2) with $y=z$. Thus $\phi$ is injective on $Y$. Suppose $A$ is $k$-free and a nonzero-step cyclic $k$-term progression lies in $\phi(Y)$. Lift each entry using its unique preimage. The $k-2$ consecutive midpoint equations lift by (2), so all consecutive integer differences agree. The first two image values differ, hence this common integer difference is nonzero. Reversing the list if needed gives a forbidden progression in $A$. This also covers a modular progression that revisits a residue.

Take $M=4s$. The cyclic image contains at least $n/2$ points, and its integer representatives are $k$-free. Taking two copies of the representatives in $[0,M)$ and $[2M,3M)$ gives at least $n$ points. A progression meeting both intervals would have a pair of consecutive terms in one interval and a crossing pair, with incompatible differences. This proves $b_k(n)\le12s$. Conversely an extremizer in the least interval of length $b_k(n)$ has at most $2b_k(n)-1$ distinct sums. For each $1\le H\le4s$, a uniform translated cyclic interval of length $H$ meets the image in at least $nH/(8s)$ points on average. Unwrapping the interval gives

$$
       r_k(H)\ge\frac{nH}{8s}\qquad(1\le H\le4s).            \tag{3}
$$

A translate of $A$ lies in $S$, so $H=n$ is available. This finishes (1).

## Growth at the same cardinality

Set $L_n=\log(n/r_k(n))$ and $d=\lceil\log_2 k\rceil$. At fixed $k$,

$$
 L_n-\log8\ \le\ \log\frac{\sigma_k(n)}n\ \le\ L_n+O_k((1+L_n)^{1/d}).    \tag{4}
$$

Indeed $r_k(2nm)\ge r_k(n)r_k(m)$. Write the constructed set as $X+2nY$ with $X\subset[0,n)$ and $Y\subset[0,m)$ ordinary extremizers. Each adjacent midpoint defect of the $X$ digits is divisible by $2n$ and has magnitude less than $2n$. The two digit sequences are therefore ordinary progressions, and at least one is nonconstant whenever the original progression is nonconstant. Choose $m=\lceil\exp(L_n+C_k(1+L_n)^{1/d})\rceil$. For sufficiently large $C_k$ the Rankin–O'Bryant bound gives $r_k(m)\ge e^{L_n}$, since $\log r_k(m)\ge\log m-O_k((\log m)^{1/d})$. It follows that $b_k(n)\le2nm$, which proves (4) using (1). In particular $\log(\sigma_k(n)/n)/L_n\to1$, since Szemerédi's theorem gives $L_n\to\infty$. An explicit asymptotic equivalent for $r_k$ remains open. [O'Bryant, Theorem 1](https://arxiv.org/abs/0811.3057)

## Restricted sums

For finite integer sets $C,D$, let $C\mathbin{\hat+} D$ consist of sums of two unequal entries, one from each set. Write $U(N)$ for the maximum of $|(C+D)\setminus(C\mathbin{\hat+}D)|$ subject to $|C+D|\le N$. Then

$$
                \tfrac12 r_3(N)\le U(N)\le8r_3(N)\qquad(N\ge1).              \tag{5}
$$

Each omitted sum must equal $2x$ for a unique $x\in C\cap D$, and every representation of that sum has both summands equal to $x$. Let $X$ be the set of these $x$. Then $X$ is three-term-free and $X+X\subseteq C+D$. Project $X$ with $M=4N$ and crop to an interval of length $N$. This gives at least $|X|/8$ points in an ordinary three-term-free set there. For the converse let $C=D$ be a three-term-free interval extremizer of length $\lceil N/2\rceil$. Its sumset has size at most $2\lceil N/2\rceil-1\le N$, and each doubled point is omitted by the restriction. Partitioning an $N$-term interval into two parts gives $r_3(N)\le2r_3(\lceil N/2\rceil)$. [Schoen's restricted-sum estimate](https://link.springer.com/article/10.1007/s11139-025-01157-9)

## Adding a different set

For every nonempty finite integer set $B$, with $m=|B|$ and $A$ a $k$-free set of size $n$,

$$
        |A+B|^2\ \ge\ m\,|A+A|\ \ge\ \frac{mn^2}{8r_k(n)}.                  \tag{6}
$$

Indeed, putting $K=|B+A|/m$, Plünnecke's inequality gives a nonempty $T\subseteq B$ with $|T+A+A|\le K^2|T|$. A translate of $A+A$ lies inside this sumset, and $|T|\le m$. In particular $|A-A|/n\ge\sqrt{n/(8r_k(n))}$ on taking $B=-A$. The proof of (2) applies to the ordinary sumset of the two endpoints. Comparing the minimum *difference* set to $b_k(n)$ within absolute factors remains a separate question. [Petridis, Theorem 1.1](https://arxiv.org/abs/1101.3507)

## Verification

Lean verifies (2), the bound $|A|\le r_k(12|A+A|)$ and the bound $|A|^2\le8|A+A|r_k(|A|)$ for every finite integer set $A$ avoiding a nonzero-step $k$-term progression, for every $k\ge3$. It uses the ordinary interval extremal number from the formal Erdős statement. The three declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. [Lean source](../tools/erdos142/SumsetProjection.lean) · [Two-interval packing dependency](../tools/erdos142/Doubling.lean)

To replay in the event's pinned formal-conjectures checkout, point `src` at this research checkout's `tools/erdos142` directory and run the following commands.

```sh
out=$(mktemp -d)
lake env lean --root="$src" -o "$out/Doubling.olean" "$src/Doubling.lean"
lean_bin=$(lake env which lean)
math_path=$(lake env printenv LEAN_PATH)
LEAN_PATH="$out:$math_path" "$lean_bin" --root="$src" "$src/SumsetProjection.lean"
```

Run `python3 tools/erdos142/check_sumset_projection.py` from the research checkout. It checks all 431,426 affine projections in the indicated examples, determining good centers by direct enumeration of endpoint pairs. It independently checks injectivity and cyclic progression-freeness for $k=3,4,5$, all 34,500 conditional residue counts for the indicated primes through 31, and all 16,129 pairs of nonempty subsets of $[0,7)$ for the restricted-sum calculation. No random sampling is used. [Python checker](../tools/erdos142/check_sumset_projection.py)
