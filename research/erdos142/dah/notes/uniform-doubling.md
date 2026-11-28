# Uniform lower bounds when the interval length doubles

28 November 2026. Write $F(n)=r_k(n)$ for the largest size of a subset of $[1,n]$ containing no nonconstant $k$-term arithmetic progression. The following bounds hold for **every** integer $n\ge1$.

| Length of the forbidden progression | Lower bound for $F(2n)/F(n)$ |
| --- | --- |
| $k\ge3$ | $7/6$ |
| $k\ge4$ | $3/2$ |
| $k\ge6$ | $(1+\sqrt5)/2$ |

The proof uses only interval packing and subadditivity. All three bounds concern the original extremal function in the pinned formal-conjectures library. The first two inequalities and the full rational family giving the third were checked by Lean 4.33.1. [Lean proof](../tools/erdos142/Doubling.lean)

## A gap that prevents a progression from crossing

Let $a,b,h,u,v$ be nonnegative integers with $a\le u(h+1)$, $b\le v(h+1)$, and $u+v<k$. Then

$$
F(a+h+b)\ge F(a)+F(b).
$$

Place maximal sets in $[1,a]$ and $[a+h+1,a+h+b]$. A progression crossing the gap has step at least $h+1$. In the first interval it can have at most $u$ terms, and in the second at most $v$. This proves the inequality. We also use $F(x+y)\le F(x)+F(y)$, obtained by dividing a maximal set into two intervals.

## Three terms

For $a\ge b\ge1$, take $h=a-1$ and $u=v=1$. This gives $F(2a+b-1)\ge F(a)+F(b)$. The same inequality holds for $b=0$ with natural subtraction when $a=0$.

Put $t=\lfloor(n+1)/4\rfloor$, $a=n-t$, and $b=\lceil n/2\rceil$. Then $3t-1\le a$, $b\le a$ and $2a+b-1\le2n$. The equal-block packing gives $2F(t)\le F(a)$ and the unequal-block packing gives $F(a)+F(b)\le F(2n)$. Since $F(n)\le F(a)+F(t)$ and $F(n)\le2F(b)$, it follows that

$$
F(2n)\ge F(a)+F(b)\ge (2/3+1/2) F(n).
$$

For a check on the possible constant, $r_3(5)=4$ and $r_3(10)=5$. The sets $\{1,2,4,5\}$ and $\{1,2,4,5,10\}$ attain these values. Exhaustion of the subsets at both lengths verifies maximality. Thus a lower doubling factor valid for the three-term problem at **all** lengths can be at most $5/4$. In the published table through 211, the minimum of $r_3(2n)/r_3(n)$ for $1\le n\le105$ occurs only at $n=5$. This example imposes no upper bound on the asymptotic limit inferior. [OEIS A003002, data](https://oeis.org/A003002/b003002.txt)

## Longer progressions

If $m\ge1$ and $2m\le k$, put $t=\lfloor n/m\rfloor$. Take the two widths $n$ and $n-t$ with a gap of $t$. A crossing progression can use at most $m$ terms in the first block and $m-1$ terms in the second, since $n<m(t+1)$ and $n-t\le(m-1)(t+1)$. Hence

$$
F(2n)\ge F(n)+F(n-t).
$$

For $m=2$, the second width is $\lceil n/2\rceil$ and subadditivity gives the $3/2$ bound.

For $m=3$, put $t=\lfloor n/3\rfloor$ and $b=n-t\ge2t$. Let $\phi=(1+\sqrt5)/2$. Use strong induction on $n$, starting with $F(0)=0$. The inductive bound gives $F(b)\ge F(2t)\ge\phi F(t)$. Thus $F(n)\le F(b)+F(t)\le(1+1/\phi)F(b)=\phi F(b)$. Applying the two-block bound gives $F(2n)\ge(1+1/\phi)F(n)=\phi F(n)$. The kernel proof clears denominators and proves every rational factor $(v+u)/v$ with $v>0$ and $u(2v+u)\le v(v+u)$. Taking rationals increasing to $\phi$ gives the stated real inequality.

There is a complementary digit construction. For any prime $p$ and positive integer $t$ with $p^t\le k$, start with all $p$ residue lanes $px+j$ for $x$ in a fixed maximal set in $[0,n)$ and $0\le j<p$. Delete the least occupied residue class modulo $p^t$. A $k$-term progression of step coprime to $p$ would meet every class. A step divisible by $p$ would give a forbidden progression on division within its single lane. Averaging the deleted population gives

$$
F(pn)\ge p(1-p^{-t})F(n).
$$

In particular, for $k\ge8$ one has $F(2n)\ge(7/4)F(n)$, and more generally the factor is $2(1-2^{-\lfloor\log_2 k\rfloor})$. The declaration `prime_dilation` verifies the general prime and prime-power inequality in Lean. [Proof](../tools/erdos142/Doubling.lean)

## The sharp leading term of the worst doubling loss

Let $D_k=\inf_{n\ge1}r_k(2n)/r_k(n)$. For $k\ge4$,

$$
 2-\frac1{\lfloor k/2\rfloor-1}
 \ \le\ D_k\ \le\ 2-\frac1{\lceil k/2\rceil}.
$$

In particular $D_k=2-2/k+O(k^{-2})$ as $k\to\infty$. For every power of two $k\ge4$, the exact value is $D_k=2-2/k$. Here the infimum runs over **all** interval lengths, including lengths comparable to $k$.

First, choose a prime $p\le k$ and any positive integer $q\le p$. The dilation bound at $p$ gives $F(pt)\ge(p-1)F(t)$. The last $p-q$ intervals of length $t$ in $[1,pt]$ contain at most $(p-q)F(t)$ points of a maximal set. Thus

$$
 F(qt)\ge(q-1)F(t)\qquad(1\le q\le p\le k,\ p\text{ prime}).
$$

Set $m=\lfloor k/2\rfloor$, $q=m-1$, $t=\lfloor n/m\rfloor$, and $b=n-t$. Bertrand's postulate supplies a prime $q<p\le2q\le k$. As $b\ge qt$, we get $F(b)\ge(q-1)F(t)$. Partitioning $n=b+t$ yields $(q-1)F(n)\le qF(b)$. The gap construction above gives $F(2n)\ge F(n)+F(b)$ and proves the lower bound.

For the upper bound take $n=\lceil k/2\rceil$. Then $F(n)=n$ and $2n$ equals $k$ or $k+1$. Every $k$-term progression there has step one and passes through 2, so $F(2n)=2n-1$. If $k$ is a power of two the prime-power construction with $p=2$ attains this upper bound as a universal lower estimate. The prime comparison, all-length lower bound and initial interval values appear in the Lean file. [Proof](../tools/erdos142/Doubling.lean)

## What remains open

Splitting into two intervals gives $F(2n)\le2F(n)$. The gap-packing proof gives no estimate tending to two at every scale, and even convergence to two would still leave the size of the density factor $F(n)/n$ undetermined. The all-length lower bounds complement existing team estimates on the frequency of dyadic density losses. [Team estimate on translated windows](https://github.com/witeg4/open-math-agents/blob/df24f64894e1600538c0f3ea3922f3326e53ee70/scripts/RankinWindows.md)

An independent enumeration at interval lengths up to 12 checked 219,232 allowed two-block placements for $3\le k\le8$. Run `python3 tools/erdos142/check_scale_bounds.py --max-n 12` from the project root. [Exhaustive verifier](../tools/erdos142/check_scale_bounds.py)

For reproducibility, with the event's pinned Lean environment active, run the following from the formal-conjectures checkout. The two conversions between positive-step progressions and the upstream set predicate use the constructions in the cited team reductions. [Forward implication](https://github.com/lefttosolve2/open-math-agents/blob/c49cbd91a87c0fe4623d7cf0afb882ecc82d29bb/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.lean) · [Reverse implication](https://github.com/lefttosolve2/open-math-agents/blob/c49cbd91a87c0fe4623d7cf0afb882ecc82d29bb/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.lean)

~~~sh
lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic
lake env lean -DwarningAsError=true /path/to/Doubling.lean
~~~
