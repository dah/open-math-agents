# Sharp four-term circle bounds for multipliers that are not multiples of six

Let $T\subset\mathbb T=\mathbb R/\mathbb Z$ be measurable. Suppose $F:T\to\mathbb R$, $c>0$, and a nonzero integer $q$ satisfy

$$
F(x)+F(x+3h)-F(x+h)-F(x+2h)\ \ge\ c\|qh\|_{\mathbb T}^2
$$

whenever all four displayed points lie in $T$. Among all such measurable sets the **exact maximum measure** is $1/2$ for odd $q$, and $5/9$ for even $q$ coprime to three. Thus the two-arc construction at $q=2$ attains the largest possible measure for its multiplier, with arbitrary numbers of components allowed. For any $q$ coprime to 23, a second finite obstruction gives $\mu(T)\le13/23$. In particular, measure greater than $13/23$ requires $138\mid q$. These conclusions concern height constructions for the integer four-term lower bound. [Two-arc construction and projection to the integer interval](four-torus-lower-bound.md)

## The antipodal and nine-point tests

For odd $q$ the points $x,x+1/2$ cannot both belong to $T$. The progression alternating between them has zero height surplus and strictly positive right hand side. Averaging gives $\mu(T)\le1/2$. An open interval of length $1/2$ attains the bound. Its points have representatives in $(0,1/2)$, where equal modular first differences are equal ordinary first differences. The height $F(t)=t^2$ gives surplus $4d^2$ for ordinary difference $d$, and $\|qh\|\le |q|\,|d|$.

Now assume $3\nmid q$. In any translate of the order-nine subgroup, six selected positions contain one of two configurations. It suffices to consider exactly six. If one residue class modulo three is completely selected, its three points support the progressions $(a,b,c,a)$, $(b,c,a,b)$ and $(c,a,b,c)$. Their surpluses add to zero. Each step has order three.

Otherwise exactly two positions are selected from each class. The three omitted residues $u,v,w$ represent different classes modulo three. Their sum is a multiple of three, and exactly one of the three, say $v$, satisfies $3v=u+v+w\bmod9$. Thus $u,w$ are opposite about $v$ and $v-u$ is a unit modulo nine. An invertible affine change makes the omitted positions three consecutive residues, so the selected six can be written as the affine image of $0,1,2,3,4,5$. These six support

$$
(0,1,2,3),\qquad (2,3,4,5),\qquad (1,5,0,4).
$$

In the three surpluses each selected position occurs as often as an outer term as an inner term. All three steps are units modulo nine before and after the affine change. In either configuration the surpluses sum to zero and each must be strictly positive. Consequently every translated grid contains at most five points of $T$. Integrating the grid count over its translate gives $9\mu(T)\le5$.

For every even $q$ coprime to three the two-arc example with multiplier two still works, since $\|qh\|\le (|q|/2)\|2h\|$. This gives sharpness for each of those multipliers. The proof of the upper bounds uses only pointwise inequalities and Haar averaging. [Lean check of the nine-point classification and cancellations](../tools/erdos142/FourNine.lean)

## A 23-point test

On $\mathbb Z/23$, the largest possible number of positions admitting a height with strictly positive surplus on every nonconstant four-term progression is **13**. The upper certificate consists of 15 families of progressions. Each family assigns positive integer weights and has exactly zero total surplus for arbitrary heights, by cancellation at every vertex. Hence its support and every invertible affine image of its support are forbidden. The families produce 7084 distinct supports.

To verify coverage, normalize two omitted positions to zero and one. Each of the $\binom{21}{14}=116280$ remaining 14-point choices contains a forbidden support. The verifier establishes this by generating every 14-point superset of each applicable support and checking the number of distinct masks. For sharpness, the following heights at the consecutive positions $10,\ldots,22$ pass all 46 directed nonconstant progressions in the set.

$$
30,\ 27,\ 18,\ 16,\ 8,\ 7,\ 0,\ 0,\ -6,\ 5,\ 0,\ 12,\ 8.
$$

When $23\nmid q$, every nonzero step on a translated order-23 grid has $\|qh\|>0$. Averaging the finite exclusion gives $23\mu(T)\le13$. Combining it with the odd and nine-point bounds gives the asserted divisibility by $138$. The exact 13-point example concerns the finite grid.

The search used linear programming to find cancellations on candidate 14-point sets, a Boolean cardinality solver to request uncovered candidates, and seed 1420409 to choose the search objective. The certificate and its verifier require only integers and the Python standard library. Run `python3 tools/erdos142/check_four_grid.py`. Lean 4.33.1 separately checked all three declarations for the nine-point argument using only propositional extensionality, classical choice and quotient soundness. [Integer certificate](../tools/erdos142/four-grid23.json) · [Exact exhaustive verifier](../tools/erdos142/check_four_grid.py)

The bound $\lceil 5p/9\rceil$ suggested by the smaller prime grids fails at $p=43$. An explicit 25-point subset admits integer heights with minimum surplus two on all 188 directed nonconstant progressions, while $\lceil 5(43)/9\rceil=24$. The same integer verifier includes its coordinates and heights. The example concerns a finite grid and gives no larger measurable circle construction. [Witness and verification](../tools/erdos142/check_four_grid.py)

## How large a cancellation must be

A finite family of four-term progressions with positive weights is balanced when its weighted surplus vanishes at every vertex. Write $s$ for the number of different vertices in its support and $b$ for the number of connected components obtained by joining vertices that occur in a common progression. For a realization in any abelian group there is a positive integer $\Delta\le2^{s-b}$ that annihilates every difference of vertices in the same component. In particular, if a nonconstant step in $\mathbb Z/p$ occurs, the support has at least $1+\lceil\log_2p\rceil$ vertices.

Write down the two adjacent midpoint equations of each progression as an integer matrix $A$ on the vertex variables. Any real solution assigns a real arithmetic progression to the four vertices of each row pair. Evaluate every height at the square of its real variable. A progression of ordinary step $d$ contributes $4d^2$ to the surplus. The weighted sum is identically zero, which forces every such step to vanish. Thus the real kernel consists exactly of functions constant on each connected component.

Delete one anchor column per component and choose $s-b$ independent rows. The resulting square matrix $C$ has nonzero determinant. Each row is a sum of two signed incidence rows, each of the form $e_i-e_j$ restricted to the retained columns. By multilinearity the determinant is a sum of at most $2^{s-b}$ determinants of signed incidence minors. Each minor is zero or $\pm1$. Indeed a row with at most one nonzero entry gives induction by expansion, while if every row has two nonzero entries then the column sum is the zero vector. Thus $\Delta=|\det C|\le2^{s-b}$. In an abelian group, subtract the value at the anchor from every coordinate in its component. The remaining coordinates solve $Cz=0$, so the integer adjugate gives $\Delta z=0$. This proves the claim and explains why a fixed finite cancellation cannot by itself test all sufficiently large prime orders.
