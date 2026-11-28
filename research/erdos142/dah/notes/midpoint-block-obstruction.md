# An upper bound on the area of a two-dimensional midpoint block

28 November 2026. Let $T\subset(\mathbb R/\mathbb Z)^2$ be measurable. Suppose there is a real-valued height $F$ on $T$ for which
$$
 F(x)+F(z)>2F(y)
$$
whenever $x+z=2y$ on the torus, $x\ne z$, and all three points lie in $T$. Then
$$
 \mu(T)\le\frac{19}{49}=0.387755\ldots .
$$
This applies to the two-dimensional block in the Elsholtz–Hunter–Proske–Sauermann construction and to our block of area approaching $1/2-1/\sqrt{24}=0.295876\ldots$. For this class of two-dimensional blocks the coefficient $2\sqrt{\log(1/\mu(T))}$ in the shell bound is therefore at least $1.946670\ldots$. This statement bounds a construction parameter. The actual extremal function $r_3(N)$ can also be studied by other methods. [Original midpoint framework](https://arxiv.org/html/2406.12290v1) · [Local three-term construction](torus-lower-bound.md)

## Finite obstruction

A nonempty finite set is *balanced* if every element is the midpoint of two distinct elements of the set. No finite subset of $T$ can be balanced, since an element of maximum height would have to fall strictly below its two endpoints' average. More generally, a finite set admits a strictly midpoint-convex height exactly when it contains no nonempty balanced subset. To see sufficiency, repeatedly remove a point which is not the midpoint of two distinct remaining points. If all points are removed, give them powers of three as heights, decreasing in the order of removal. In every nontrivial midpoint triple at least one endpoint is removed before its middle, giving the required strict inequality. [Balanced-set terminology, Bedert](https://link.springer.com/article/10.1007/s00493-023-00069-w)

The largest sizes of subsets of the following grids containing no nonempty balanced subset are

| Grid | Maximum |
| --- | ---: |
| $(\mathbb Z/3)^2$ | 4 |
| $(\mathbb Z/5)^2$ | 10 |
| $(\mathbb Z/7)^2$ | 19 |

For each translation of the seven-by-seven subgroup in the real torus, at most 19 translated points belong to $T$. Averaging over all translations gives $49\mu(T)\le19$. This transfer needs no regularity or boundedness of the height. If the height only controls a multiple $q$ of endpoint differences, the same conclusion holds whenever $7\nmid q$ and its lower control is strictly positive on nonzero differences in this grid.

## A limitation uniform in the block dimension

Let $s$ be the measure of a height block in $\mathbb T^D$. It suffices here that the midpoint surplus be nonnegative for every triple and strictly positive when $q(x-z)\ne0$, with any fixed nonzero integer $q$. Then
$$
 s^{1/D}\le\kappa,\qquad
 \kappa=\inf_{\lambda>0}\frac{e^{\lambda/3}(1-e^{-\lambda})}{\lambda}
       \simeq0.8414344 .
$$
Consequently the coefficient $2\sqrt{2\log(1/s)/D}$ produced by the usual quadratic product-shell bound is at least $2\sqrt{2\log(1/\kappa)}\simeq1.17524$, uniformly over block dimensions. This lower limit on the coefficient concerns the shell formula.

For every odd prime $p\nmid q$, a translated copy of the $p$-grid supplies a set $A\subset\mathbb F_p^D$ with $|A|\ge sp^D$ and the same midpoint-height property. In $A^m$ there are at most $(m+1)^{|A|}$ vectors of symbol counts. A largest class with identical symbol counts has at least $|A|^m/(m+1)^{|A|}$ elements and is three-term-free. Indeed the sum of the coordinate heights is the same for its three purported points. At least one unequal pair of endpoints would contribute a strictly positive surplus in its coordinate. If the endpoints agree in every coordinate, the midpoint agrees as well since $p$ is odd.

By Ellenberg and Gijswijt's monomial bound, a three-term-free subset of $\mathbb F_p^t$ has size at most $3$ times the number of monomials in $t$ variables of individual degree at most $p-1$ and total degree at most $(p-1)t/3$. For $0<v<1$, this gives the upper bound $3\big((1+\cdots+v^{p-1})v^{-(p-1)/3}\big)^t$. Apply it with $t=Dm$, take $m$-th roots, then let $m$ tend to infinity. We obtain
$$
 s^{1/D}\le\frac{1+\cdots+v^{p-1}}{p\,v^{(p-1)/3}}.
$$
Set $v=\exp(-\lambda/p)$ and take arbitrarily large primes $p\nmid q$. The right side converges to the quantity minimized above. Even the explicit choice $\lambda=2$ gives $s^{1/D}\le e^{2/3}(1-e^{-2})/2<0.843$. [Ellenberg and Gijswijt, Theorem 4](https://annals.math.princeton.edu/wp-content/uploads/annals-v185-n1-p08-p.pdf)

## Two exhaustive checks

The Python check selects the first two removed points and normalizes them to $(0,0),(1,0)$ by an affine change of coordinates over $\mathbb F_p$. Each horizontal row contains at most $(p+1)/2$ selected points, since a first removed point on that row has at most one occupied point in each reflected pair. Write $U,V$ for the occupied positions in rows $y,-y$, with $y\ne0$. Then $U$ is disjoint from both $-V$ and $2-V$, since the two normalized points are removed before any point of those rows. On row zero the first deletion forbids reflected pairs around zero; the second forbids them around one after zero is removed.

Multiplying $y$ by a unit places a pair of rows of maximum combined size at $y=\pm1$. The maps $(x,y)\mapsto(x+ty,y)$ and $(x,y)\mapsto(x,-y)$ still fix both normalized points. The checker chooses the least representative of the first pair under these maps, then enumerates every allowable remaining row pair of the required total size. For each candidate $A$ it computes all midpoints of distinct pairs, replaces $A$ by the intersection with those midpoints and repeats. A nonempty fixed point is a balanced subset. Any balanced subset persists under every such iteration.

At size 20 on the seven-by-seven grid this checked 269,010 normalized candidates. Every one contained a balanced subset. At size 19 a witness was
$$
 \{(0,0),(1,0),(2,0),(0,1),(2,1),(1,2),(3,2),(1,4),(3,4),(4,4),
 (5,4),(0,5),(2,5),(3,5),(5,5),(1,6),(3,6),(4,6),(6,6)\}.
$$
Since containing no balanced subset is hereditary, the size-20 exclusion also excludes larger sets. Run `python3 tools/erdos142/check_balanced_grid.py 7 20` and repeat with size `19`. [Python checker](../tools/erdos142/check_balanced_grid.py)

The Rust check fixes three successive deleted points. An off-axis third point can be normalized to $(0,1)$, and collinear choices are tested individually. Each of the three exposed points forbids pairs of further points related by reflection in it. The program enumerates independent sets of the required size in this conflict graph. Its pruning partitions candidate vertices into groups of pairwise conflicts, allowing at most one point per group. At each complete candidate, it repeatedly removes one exposed point, computing reflections directly. The search at size 20 visited 8,380,407 nodes and checked 2,857,987 complete candidates. It excluded every one and separately found a size-19 witness. Both searches are deterministic and require no random seed. [Rust verifier](../tools/erdos142/verify_balanced_grid.rs)

```sh
rustc --edition=2021 -O tools/erdos142/verify_balanced_grid.rs -o /tmp/erdos142_balanced_grid
/tmp/erdos142_balanced_grid 7 20
/tmp/erdos142_balanced_grid 7 19
```
