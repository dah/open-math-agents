# How much can two shifted copies of a three-term-free set gain?

For any sequence $w(N)\to\infty$, there are three-term-progression-free sets $A_N\subset[0,N)\cap\mathbb Z$ of size at least $r_3(N)/w(N)$ with the following property. For any $H(N)=o(\min(w(N),N^{1/3}))$, uniformly over positive odd $h\le H(N)$,

$$
\max\{|D|:D\subset 2A_N\cup(2A_N+h),\ D\text{ is three-term-free}\}
=(1+o(1))|A_N|.
$$

Here $2A$ denotes dilation. Keeping the even copy alone attains $|A_N|$. Even when one may keep different subsets from the two copies, every shift in this range can yield a vanishing relative gain. For example $w(N)=\log\log N$ permits all odd $h\le\sqrt{\log\log N}$ simultaneously. Whether exact maximizers admit an effective choice of shift remains open. Earlier work supplies a fixed positive fraction of forced deletions for shifts as large as $N/1000$. [Two-copy criterion](offset-matchings.md) · [Earlier shift range](matchings-at-linear-shifts.md)

## Progression-free rows from a finite-field norm

Lev used this anisotropic quadratic graph for a Fourier-uniform cap in characteristic three. The same norm identity works in every odd characteristic. Here we need an additional estimate for each nonzero norm sphere and an integer lifting argument to control both copies. [Shao's account of Lev's construction, §4](https://arxiv.org/html/2611.29676v1#S4)

For an odd prime $p$, choose a nonsquare $d$ and write $Q(u)=u_1^2-du_2^2$ over $\mathbb F_p$. Let $[a]_p\in\{0,\ldots,p-1\}$ be the integer representative. With $B=4p$, use the rows

$$
 R(u)=B^2[u_1]_p+B[u_2]_p+[Q(u)]_p,\qquad A_p=\{R(u):u\in\mathbb F_p^2\}.
$$

All $p^2$ rows are distinct and lie in $[0,20p^3)$. In an integer midpoint equation, the lowest digit defect has absolute value $<2p<B$ and is divisible by $B$, so it is zero. Division and repetition give zero defects in the other two digits. Modulo $p$ the endpoint parameters are therefore $u+v,u-v$ at a center $u$. The quadratic defect equals $2Q(v)$, which vanishes only for $v=0$.

## Uniform mixing on each nonzero sphere

Put $S_c=\{v:Q(v)=c\}$ for $c\ne0$. Identifying $\mathbb F_p^2$ with $\mathbb F_{p^2}$ makes $Q$ the field norm. The norm is $z\mapsto z^{p+1}$ on the cyclic multiplicative group, so $|S_c|=p+1$. Multiplication by norm-one elements acts freely on nonzero vectors. Its transpose action on nonzero frequencies is free as well, since for any such multiplier $L\ne I$ the matrix $L-I$ is invertible.

For $v\ne0$, the intersection $S_c\cap(v+S_c)$ lies on an affine line by subtraction of the two quadratic equations. The restriction of $Q$ to a line has nonzero quadratic coefficient by anisotropy, giving at most two points. Writing $s=p+1$ and summing squared intersection sizes, the additive energy of $S_c$ is at most $s^2+2(s^2-s)\le3s^2$. The fourth moment of its unnormalized Fourier transform is $p^2$ times this energy, by character orthogonality. Every nonzero frequency belongs to an orbit of size $s$ on which the transform is constant. Hence the averaging operator

$$
 T_cf(u)=s^{-1}\sum_{v\in S_c}f(u+v)
$$

has norm at most $(3p^2/s^3)^{1/4}$ on mean-zero $L^2(\mathbb F_p^2)$. In particular, for any varying subsets $F_p\subset\mathbb F_p^2$ and any nonzero radii $c_p$, all but $o(p^2)$ centers have

$$
 |T_{c_p}1_{F_p}(u)-|F_p|/p^2|\le p^{-1/16}.
$$

This follows by Chebyshev with the uniform probability measure.

## Returning from modular to integer progressions

Map each parameter to the unit cube by $\phi_p(u)=([u_1]_p,[u_2]_p,[Q(u)]_p)/p$. The uniform point measures tend weakly to Lebesgue measure. Indeed, test an integer Fourier frequency $(a,b,t)$. For fixed $t\ne0$ and all sufficiently large $p$, the two one-variable quadratic character sums each have absolute value $\sqrt p$. Squaring the absolute value and summing first in one variable at each fixed difference proves this: only the zero difference survives. Their normalized product has size $1/p$. When $t=0$ each nonconstant fixed character has average zero for large $p$. Trigonometric approximation gives equidistribution on the torus, hence on interior boxes of the cube. Boundary strips have limiting mass equal to their volume.

Take any sequence of odd $1\le h=o(p)$. In a three-term-free subset of $2A_p\cup(2A_p+h)$ let $E_p,O_p$ be the parameters retained in the even and odd copies. Pass to a weakly convergent subsequence for each restricted measure, giving limits $e(t)\,dt$ and $o(t)\,dt$. Both densities lie in $[0,1]$ since each measure is bounded by the uniform graph measure. Their normalizing denominator throughout is $p^2$.

We prove that almost everywhere $e(t)>1/2$ forces $o(t)=0$. Suppose an interior common Lebesgue point has $e(t)>1/2$ and $o(t)>0$. Take a cube $K$ centered at $t$, of radius $r$, and a concentric cube $K_0=(1-\delta)K$. Choose $\delta>0$ small using $e(t)>1/2$. By differentiation, for all sufficiently small $r$,

$$
 |K_0|>2\int_K(1-e),\qquad \int_{K_1}o>0,
$$

where $K_1$ is the cube of radius $\delta r/4$ with the same center. Fix such an $r$ with $K$ inside the unit cube. Vertical bars on cubes denote volume. For $y$ with $\phi_p(y)\in K_1$ and $x$ with $\phi_p(x)\in K_0$, the physical point

$$
 2\phi_p(y)-\phi_p(x)+(0,0,h/p)
$$

lies in $K$ for large $p$, as $h/p\to0$. Use the sphere $S_{h/2}$, where division by two is in the field. If $x=y+v$ on this sphere, reduction of all three coordinates shows the reflected point is exactly $\phi_p(y-v)$. In particular the integer row defect equals $h$.

Apply the mixing estimate to the parameters in $K_0$ and to the parameters in $K$ that are missing from $E_p$. The proportions of these sets tend respectively to $|K_0|$ and $\int_K(1-e)$ because all box boundaries are null. For all but $o(p^2)$ centers the first neighbor proportion is greater than twice the second. There are enough centers in $O_p\cap\phi_p^{-1}(K_1)$ to choose one of these good centers. Among its directions with $x$ in $K_0$, both endpoints $y+v,y-v$ lie in $K$. Directions having either endpoint missing from $E_p$ have proportion at most twice the missing neighbor proportion, by the symmetry $v\leftrightarrow-v$. Thus some direction has both endpoints in $E_p$. These distinct even endpoints and the retained odd center form a three-term progression.

Interchanging the two copies uses $S_{-h/2}$ and vertical displacement $-h/p$. It proves $o(t)>1/2$ forces $e(t)=0$ almost everywhere. Therefore $e+o\le1$ almost everywhere. Compactness now gives $\limsup(|E_p|+|O_p|)/p^2\le1$ for every such sequence. Choosing a maximizing shift on any finite window shows the same bound holds uniformly for odd $h\le H_p=o(p)$.

## Embedding in an interval of any sufficiently large length

Put $X=\lfloor\min(w(N)/100,(N/80)^{1/3})\rfloor$. By Bertrand's postulate choose an odd prime $X/2<p\le X$ for large $N$. With $M=40p^3$ and $s=\lfloor N/M\rfloor$, take an extremal $T\subset[0,s)$ and set $A_N=MT+A_p$. This lies in $[0,N)$. In every midpoint equation the lower-digit defect has absolute value $<M$, so the upper and lower equations vanish separately. Thus $A_N$ is three-term-free. Partitioning $[0,N)$ into intervals of length at most $s$ gives

$$
 r_3(N)\le\lceil N/s\rceil r_3(s)\le2M r_3(s),\qquad
 |A_N|=p^2r_3(s)\ge r_3(N)/(80p).
$$

Here $s\ge N/(2M)$ and $80p\le w(N)$. Each fiber indexed by $t\in T$ contributes a translate of the doubled pair of copies of $A_p$. Restrict any progression-free selection to each fiber and sum the bounds just proved. This gives the asserted upper bound since $H(N)=o(p)$, and keeping the even copy gives the matching lower bound.

## Finite checks

Run `python3 tools/erdos142/check_paired_lanes.py` from the repository root. It checks norm-one orbits, all nonzero difference multiplicities and the exact additive energy on all 548 nonzero spheres at the odd primes through 67. At every odd prime through 23 it independently enumerates integer row triples for both signs of every positive odd shift below the prime, and compares all 58,614 oriented witnesses with the reflected finite-field neighbors. The asymptotic argument above is a written proof. [Deterministic checker](../tools/erdos142/check_paired_lanes.py)
