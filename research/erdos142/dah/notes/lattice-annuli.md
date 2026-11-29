# Compressing lattice annuli to an interval

Let $N\ge1$, $k\ge3$, $d\ge2$ be integers and put $J=\lfloor(k-1)^2/4\rfloor$. For the ordinary integer extremal function,

$$
 r_k(N)\ \ge\ \frac{1-e^{-1}}{16}\,\frac N{2^d}
       \min\{1,dJ N^{-2/d}\}.                                      \tag{1}
$$

In particular, with natural logarithms,

$$
 r_3(N)\gg N\sqrt{\log N}\,
    \exp[-2\sqrt{2\log 2\,\log N}].                                 \tag{2}
$$

The factor at this classical exponential coefficient is $(\log N)^{1/2}$ here and $(\log N)^{1/4}$ in Elkin's bound. The smaller exponential coefficients already obtained from torus blocks give stronger lower bounds for sufficiently large $N$. The feature of (1) is that an ordinary Euclidean annulus suffices. Its volume and the volume of its doubled ball control the integer construction, with constants uniform in the dimension. [Elkin's bound](https://arxiv.org/abs/0801.4310) · [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/html/2406.12290v1) · [Ten-dimensional torus construction](projected-three-term-block.md)

## An averaging inequality for sets with few sums

For any finite $k$-free set $X$ in a finite-rank lattice and any integer $N\ge1$, write $n=|X|$ and $s=|X+X|$. Then

$$
             n\le 8 r_k(N)(1+s/N).                                  \tag{3}
$$

To reduce to the integers, choose a lattice basis and apply the integer linear functional $x\mapsto\sum_{i=0}^{d-1} q^i x_i$, taking $q$ larger than one plus the maximum coordinate diameter of $X+X$. It is injective on $X+X$ by reducing a difference successively modulo $q$. It is injective on $X$ as well, since a translate of $X$ lies in $X+X$. All consecutive midpoint equations in a progression of image points lift, so the image is $k$-free and has exactly $s$ sums. The empty case is immediate.

Apply the midpoint projection with modulus $M=4\max(N,s)$. It produces at least $n/2$ different points of a $k$-free set on that cycle. A uniform interval of length $N$ meets it in at least $nN/(2M)$ points on average. Unwrapping gives (3). In particular, for a random finite $k$-free set with finite expectations,

$$
           r_k(N)\ge\frac{\mathbb E|X|}{8(1+\mathbb E|X+X|/N)}.       \tag{4}
$$

The expectations can be estimated separately. The same argument applies to lattice translates after moving the entire configuration back to the lattice. [Midpoint projection, including verification for the ordinary extremal number](sumsets-and-intervals.md)

## A lattice with a prescribed empty ball

Write $v_d$ for the volume of the Euclidean unit ball. There exist a full-rank lattice $\Lambda$ of determinant $D$ and a length $\lambda>0$ for which $v_d\lambda^d=D/2$ and every nonzero vector of $\Lambda$ has length at least $\lambda$.

For fixed $d\ge2$, let $p$ run through large primes and set $v_d\lambda^d=p/2$. The number of integer vectors of length less than $\lambda$ is at most $v_d(\lambda+\sqrt d/2)^d$, since the disjoint unit cubes centered at those vectors fit in this larger ball. For all sufficiently large $p$ this is strictly less than $p$, and $1<\lambda<p$. Choose a uniform row $u\in\mathbb F_p^d$. Each nonzero candidate vector in the ball is nonzero modulo $p$, so its dot product with $u$ vanishes with probability exactly $1/p$. With positive probability the row annihilates none of them. This row is nonzero, since the ball contains a unit vector. The kernel in $\mathbb Z^d$ has index and determinant $D=p$ and has the required minimum length. The choice of $p$ may depend on $d$ without changing the equality $v_d\lambda^d=D/2$.

## Why the annulus works

Choose $R>0$ by $v_d(2R)^d=ND$. For a uniform translate $w$ modulo $\Lambda$, take

$$
       X_w=\{x\in\Lambda:R^2-J\lambda^2<\|x+w\|^2<R^2\}.
$$

Put $m=k-1$ and $j=\lfloor m/2\rfloor$, so $j(m-j)=J$. Along an ordinary lattice progression of step $h\ne0$, the squared norms $Q(i)=\|x+w+ih\|^2$ satisfy

$$
       (1-j/m)Q(0)+(j/m)Q(m)-Q(j)=J\|h\|^2\ge J\lambda^2 .
$$

If the progression lay in $X_w$, the left side would be strictly less than $J\lambda^2$. Thus every $X_w$ is $k$-free.

For every bounded measurable set $E$, averaging the number of points of $\Lambda+w$ in $E$ gives $\operatorname{vol}(E)/D$ by tiling space with a fundamental parallelepiped. The same formula holds with $2w$, since doubling preserves uniform measure on $\mathbb R^d/\Lambda$. Each sum of two points of $X_w$, translated by $2w$, lies in the ball of radius $2R$. Therefore

$$
 \mathbb E|X_w+X_w|\le N,\qquad
 \mathbb E|X_w|=\frac{N}{2^d}\left[1-\big(1-J\lambda^2/R^2\big)_+^{d/2}\right],
$$

where $a_+=\max(0,a)$. We have $\lambda^2/R^2=4(2N)^{-2/d}\ge2N^{-2/d}$. The bracket is at least $(1-e^{-1})\min(1,dJ N^{-2/d})$, by $1-z\le e^{-z}$ and concavity of $1-e^{-z}$ on $[0,1]$. Substitution in (4) proves (1). For (2), choose $d$ nearest $\sqrt{2\log N/\log2}$. The unsaturated term of the minimum applies for large $N$, and rounding changes $d\log 2+2\log N/d$ by $O(1/d)$.

## Verification

Lean 4.33.1 checks the stronger integer inequality $N|X|\le8\max(N,|X+X|)r_k(N)$ used in (3), with the standard definition of the interval extremal number. The axiom report lists propositional extensionality, classical choice and quotient soundness. The Euclidean volume and lattice arguments above are written proofs. [Lean theorem `arbitrary_window`](../tools/erdos142/SumsetProjection.lean)

Run `python3 tools/erdos142/check_lattice_annuli.py`. The checker enumerates lattice translates on odd meshes in dimensions two and three, at nine radii and all lengths from three through eight. It checks 9,160 nonempty translates, 78,202 point occurrences and 717,329 candidate first pairs. It also counts every actual sum and compares the total with the number of fine-grid points in the doubled ball. The test is deterministic. [Finite verifier](../tools/erdos142/check_lattice_annuli.py)
