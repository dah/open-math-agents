# Distribution of near-maximal sets across scales

28 November 2026. Let $F(n)=r_k(n)$ for a fixed $k\ge3$, using $[0,n)$ as the interval. Write $d_j=F(2^j)/2^j$. At most scales every near-maximal set has almost equal mass across a whole partition into long arithmetic progressions. The error controls every union of cells simultaneously, even when the number of cells grows.

The team previously bounded the discrepancy for each individual progression, with unrestricted common difference, and proved the translated count of exceptional exponents. I use that scale-counting principle here. The cell-union estimate below gives total variation, an explicit bound for Fourier coefficients near rationals, and a bound on the proportion of cells which are themselves far from extremal. These concern every near-maximal set at the specified lengths. Team note 191104 separately constructs a set with small centered additive energy at every length under a weaker size requirement. [Progression discrepancy, team note 191395](https://github.com/witeg4/open-math-agents/blob/df24f64894e1600538c0f3ea3922f3326e53ee70/scripts/ProgressionWindows.md) · [Uniform set construction, team note 191104](https://github.com/zeemy23/open-math-agents/blob/697a20760b98eba8a0b0e065fdee8d69412e7034/research/erdos142/uniform-sets/IntervalUniformity.md)

## A finite inequality

Take a nonempty $k$-term-free $A\subset[0,n)$ of size $s$. Fix integers $q,M\ge1$, set $n'=qM\lceil n/(qM)\rceil$, $J=n'/M$, and $c=F(M)$. Partition $[0,n')$ by residue modulo $q$, splitting each residue class in increasing order into cells of $M$ consecutive terms. Put

$$
D=1-\frac{s}{Jc},\qquad E=1-\frac{n}{n'}.
$$

1. For every union $U$ of cells,
   $$
   \left|\frac{|A\cap U|}{s}-\frac{|[0,n)\cap U|}{n}\right|\le D+E.
   $$
2. For each $0<\lambda\le1$, the proportion of cells with fewer than $(1-\lambda)c$ elements of $A$ is at most $D/\lambda$.
3. For every real $\theta$, writing $e(t)=\exp(2\pi i t)$ and $\|t\|$ for distance to the nearest integer,
   $$
   \left|\frac1s\sum_{x\in A}e(\theta x)
    -\frac1n\sum_{x=0}^{n-1}e(\theta x)\right|
   \le 2(D+E)+\min\{2,2\pi(M-1)\|q\theta\|\}.
   $$

Indeed, each cell has occupancy $a_i\le c$, because pulling its points back along its common difference preserves progression-freeness. For the cell probabilities $p_i=a_i/s$ and $u_i=1/J$, we have $u_i\ge(1-D)p_i$. Thus $u$ is a mixture with weight $1-D$ on $p$ and the total variation distance is at most $D$. Uniform measures on $[0,n)$ and $[0,n')$ have total variation distance $E$. Projecting to cells gives the first inequality. The sum of the vacancies $c-a_i$ is $JcD$, giving the second. For the third, couple the empirical measure of $A$ and the uniform measure on $[0,n')$ so their cell labels agree with probability at least $1-D$ by matching the common mass in each cell. On matched cells the phase diameter is at most $\min\{2,2\pi(M-1)\|q\theta\|\}$, and on unmatched cells it is at most two. Finally change the interval average from $n'$ to $n$ at cost at most $2E$.

## Uniform estimates for translated ranges of scales

Let $\beta=1/\lceil\log_2 k\rceil$. For all integers $a\ge0$ and $\ell\ge1$,

$$
0\le\log(d_a/d_{a+\ell})
\le\log\!\left(\frac{2^\ell}{F(2^{\ell-1})}\right)
\le C_k(\ell+1)^\beta .
$$

For the first inequality split the interval into equal halves. For the second, put the elements of a $k$-free set in $[0,2^{\ell-1})$ in the low digit of radix $2^\ell$, and use a $k$-free set in $[0,2^a)$ for the upper digit. If a nonconstant increasing $k$-term progression were present, each adjacent triple equation would give a congruence between low-digit sums. These sums lie in $[0,2^\ell)$, so the low digits form an ordinary progression. A nonconstant one, read in either direction, contradicts their choice. With constant low digits, the upper digits give a forbidden nonconstant progression. The last inequality follows from the fixed-$k$ construction of O'Bryant, enlarging the constant for small $\ell$. [O'Bryant, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59)

Choose a positive integer $h$ and $\eta>0$. In any interval of $L$ consecutive nonnegative exponents, at most

$$
h+2h C_k (L+2h+1)^\beta/\eta
$$

exponents either satisfy $j<h$ or have $\log(d_{j-h}/d_{j+h})>\eta$. To see this, write each log ratio as a sum of nonnegative one-step drops. Each drop is counted at most $2h$ times, and their entire span has length at most $L+2h$.

At each remaining $j$, take **any** integer $2^j\le n<2^{j+1}$ and any $k$-free set of size $s\ge(1-\tau)F(n)$ with $0\le\tau<1$. Use $M=2^{j-h}$ in the finite inequality. Tiling $[0,2^{j+h})$ by intervals of length at most $n$ gives

$$
\frac{F(n)}{n}\ge\frac{d_{j+h}}{1+n/2^{j+h}}.
$$

Since $Jc=n'd_{j-h}$ and $n'<n+qM$, we obtain

$$
D+E\le \tau+\eta+2^{1-h}+2q\,2^{-h}.
$$

Indeed $s/(Jc)\ge(1-\tau)e^{-\eta}/[(1+2^{1-h})(1+q2^{-h})]$ and $E\le q2^{-h}$. This estimate applies simultaneously to every $n,A,q$ just specified.

For example, take $\gamma=(1-\beta)/3$, $h=\lfloor L^\gamma\rfloor$ and $\eta=L^{-\gamma}$. The exceptional count is $O_k(L^{1-\gamma})$, uniformly in the starting exponent. Off those exceptions, for every $q\le 2^{h/2}$ every cell union has discrepancy $O_k(\tau+L^{-\gamma}+2^{-h/2})$. The same error, up to an absolute constant, bounds the centered normalized Fourier coefficient whenever $\|q\theta\|\le 2^{h/2}/n$ for at least one such $q$. This controls bands of frequencies around rationals whose denominators grow with $L$. Coefficients of order $|A|/n$ in this normalization can be much smaller than this error. The argument does not rule out the Fourier obstruction used in Roth's theorem.

## A criterion for promoting an asymptotic from a mesh

The team had already proposed filling relative mesh gaps tending to zero by iterating a two-copy packing. The inequality below records a finite modulus in terms of the extremal function at the scale ratio. [Three-term discussion](https://lefttosolve.com/p/Erdos142.erdos_142.variants.three)

For every $n,h,m\ge1$ with $2mh\le n$, the same product construction and the interval partition inequality give

$$
[F(n+h)-F(n)]F(m)\le F(h)F(m)\le F(n).
$$

Consequently, $F(n+h)/F(n)\to1$ uniformly when $h/n\to0$, since one may take $m=\lfloor n/(2h)\rfloor$ and $F(m)\to\infty$. For example, if a positive candidate $f(n)$ is eventually nondecreasing and agrees asymptotically with $F$ on a sequence $n_i$ with $n_{i+1}/n_i\to1$, squeezing between consecutive mesh points proves $F(n)/f(n)\to1$ at all lengths. Geometric scales with a fixed ratio still leave a gap in this argument.

The half-radix product and increment for Mathlib's actual three-term Roth number, and the integer form of the finite cell-mass inequality for all finite partitions, passed the Lean 4.33.1 kernel audit. The Fourier and asymptotic deductions above are written proofs. The value of the extremal density on the mesh remains open. [Lean source](../tools/erdos142/ScaleDistribution.lean)

An independent finite check enumerated every nonempty three- and four-term-free set for $1\le n\le12$ and all $1\le q,M\le n$. For each of the 793,689 comparisons it directly computed the union of cells giving the largest positive discrepancy and checked the bound using integer arithmetic. Run `python3 tools/erdos142/check_scale_bounds.py --max-n 12` from the project root. [Verifier](../tools/erdos142/check_scale_bounds.py)
