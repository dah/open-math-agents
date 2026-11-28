# A sharp constant for extracting progression-free subsets

28 November 2026. Let $3\le k\le p$, with $p$ prime. For $A\subset\mathbb Z/p\mathbb Z$, let $n=|A|$, let $T$ count ordered pairs $(a,d)$ for which the entire $k$-term progression starting at $a$ with step $d$ lies in $A$, and let $\alpha$ be the maximum size of a subset containing no such progression with $d\ne0$. If every vertex belongs to at least one nonconstant progression, then

$$
 \alpha T\ \ge\ c_k n^2,\qquad c_k=\frac{(k-1)(k+2)}{k^2}.
$$

The constant is best possible, including for sets of size $p^{1-o(1)}$ at fixed $k$ as $p\to\infty$. For three terms it is $10/9$. The desk's unconditional inequality has coefficient one, attained on every progression-free set. The improvement here quantifies what changes when every element participates. [Team's finite extraction target](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H2)

## Lower estimate

Use the simple $k$-uniform hypergraph on $A$ whose edges are the distinct underlying sets of nonconstant $k$-term progressions. Write $e$ for the number of edges and $d_v$ for a vertex degree. The assumption $k\le p$ makes each nonconstant progression have $k$ different vertices. Reversing it gives two different ordered representations of the same edge. Thus $T\ge n+2e$ and $\sum_v d_v=ke$.

The Caro–Tuza bound gives $\alpha\ge\sum_v f_k(d_v)$, where

$$
 f_k(d)=\int_0^1(1-x^{k-1})^d\,dx
       =\prod_{j=1}^d\frac{(k-1)j}{(k-1)j+1}.
$$

For completeness, label vertices independently and uniformly in $[0,1]$. Keep a vertex when it is the largest label in none of its incident edges. Each edge loses its largest label, so the retained set is independent. Conditional on a vertex having label $x$, each incident edge has probability $1-x^{k-1}$ of having another label above $x$. These events are increasing in the other labels and hence positively associated by the product-measure Harris inequality. The probability the vertex is retained is therefore at least $f_k(d_v)$. Integration by parts gives the product expression. [Caro and Tuza](https://doi.org/10.1002/jgt.3190150110) · [Random-ordering proof of the degree bound](https://arxiv.org/abs/1102.4856)

The quantity $(k+2d)f_k(d)$ increases for integer $d\ge0$. Inserting the product recurrence reduces this to
$$
 2(k-1)(d+1)-(k+2d)=(k-2)(2d+1)>0.
$$
For $d\ge1$ it follows that $f_k(d)\ge k c_k/(k+2d)$. The harmonic-arithmetic mean inequality now gives
$$
 \alpha\ge k c_k\sum_v\frac{1}{k+2d_v}
 \ge \frac{k c_k n^2}{kn+2ke}=\frac{c_k n^2}{n+2e}.
$$
Together with $T\ge n+2e$ this proves the claim. The empty set satisfies it directly. For nonempty covered sets equality requires every degree to be one and each edge to have exactly two ordered representations. These conditions also suffice.

More generally, if the minimum degree is $h\ge1$, replace $c_k$ by $(1+2h/k)f_k(h)$ in the proof. If $u$ vertices are isolated, they may all be added to an independent set of the covered part. This gives $\alpha\ge u+c_k(n-u)^2/(T-u)$ when $n>u$. For $u=n$, $\alpha=T=n$.

## Large equality examples

Fix $k\ge3$, let $L=2k-1$, set $M=\lfloor(p-1)/(2L)\rfloor$, and take a nonempty $k$-term-free set $S\subset\{0,\ldots,M-1\}$. Use
$$
 A=LS+\{0,1,\ldots,k-1\}.
$$
Its representatives lie in $[0,p/2)$, so every modular second difference vanishing modulo $p$ vanishes as an integer. In an ordered progression write each point as $Ls_i+c_i$. All second differences of the $c_i$ have absolute value at most $2(k-1)<L$. The second differences of the $s_i$ and $c_i$ must therefore both vanish. Since $S$ is $k$-term-free, the $s_i$ are constant. Within one block, the only nonconstant $k$-term progressions have steps $1$ and $-1$. Thus $n=k|S|$, $T=(k+2)|S|$, and $\alpha=(k-1)|S|$. Taking the large three-term-free sets from the torus construction gives, for each fixed $k$, examples of size
$$
 |A|\gg_k \frac{p}{(\log p)^{1/4}}
 \exp\!\left[-2\sqrt{\log(1/A_*)\log p}\right],\qquad
 A_*=1/2-1/\sqrt{24}.
$$
For large $p$, using an extremal $k$-term-free $S$ more generally gives equality examples of size $k r_k(M)$. [Three-term construction](torus-lower-bound.md)

## Checks

The exact checker computes the ordered progression counts and maximum independent subset size for every subset of each prime group up to order 17 and every $3\le k\le\min(p,7)$. It verified the inequality on 312,126 nonempty covered sets, including 1,690 instances of equality. Run `python3 tools/erdos142/check_progression_extraction.py --max-prime 17 --max-length 7`. [Exhaustive checker](../tools/erdos142/check_progression_extraction.py) · [Lean certificate for the degree comparison](../tools/erdos142/ProgressionExtraction.lean)
