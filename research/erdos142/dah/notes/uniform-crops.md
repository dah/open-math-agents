# A uniform lower bound for every interval

For every positive integer $n$, there is a three-term-progression-free set of exactly $n$ positive integers with $x^{195}\le n^{292}$ at every point. Consequently, for all $N\ge1$ and $k\ge3$,

$$
r_k(N)\ \ge\ \lfloor N^{195/292}\rfloor .
$$

The previous uniform exponent was $400/599$. The improvement uses Connor Anderson’s interval constructions, Jack Larmer’s 1610 cyclic digits and a new 345-point set on an interval of length 5284. Behrend-type bounds give larger sets for sufficiently large $N$. The assertion here includes every small and intermediate $N$ with multiplicative constant one. [Previous uniform result](zero-fiber-extension.md) · [Anderson’s certificate](https://github.com/connoranderson/open-math-agents/blob/5650e70a91a0e053a4da46073b6b05ad0d031622/research/erdos-142/wroblewski-599-400/README.md) · [Larmer’s cyclic construction](https://github.com/jacklarmer/open-math-agents/tree/351fce1a3a7fbc4d065e15d1967e53828bcc9eb9/research/Erdos142/cyclic-cube)

## The 345-point set

Work in the integer interval $[0,5287)$, grouping the points by their residues modulo 397. For the ordinary fibers use $44D+29\bmod397$, where $D$ is Wróblewski’s W32 from the pinned certificate. These 46 residues form a strong cyclic progression-free set. Each fiber contains either 13 or 14 available integer positions. The seven-point progression-free subsets of 13 positions and the eight-point subsets of 14 positions give 344 points across the fibers. Add the integer 133, which lies in a new residue class.

Any new progression would have to contain 133. Only six pairs of occupied residue classes can complete such a progression modulo 397. For each participating class the search enumerates its maximum-size progression-free subsets, retaining compatible choices on the six pairs. The resulting 345 integers have minimum 0 and maximum 5283. The entire set is listed in the certificate and can be checked directly by testing every pair of possible first and second terms. The reconstruction uses integer arithmetic and no random seed. [Coordinates and interval witnesses](../tools/erdos142/uniform-crop-certificate.json) · [Fiber search](../tools/erdos142/search_high345.py) · [Wróblewski’s data](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT)

Let $H$ be those 345 points, $m=75625$, and $S$ Larmer’s set of 1610 residues. In $S$, the congruence $u+w=2v\bmod m$ forces $u=v=w$. Thus $mH+S$ contains no nonconstant three-term progression. Reduction modulo $m$ first identifies the digits, then cancellation gives an ordinary progression in $H$. This supplies 555450 points, with largest positive coordinate 399602465 after translation by one. Two windows in our earlier 556564-point set carry the interval coverage on from 555450. [Earlier set and its mixed midpoint proof](zero-fiber-extension.md)

## Covering every size

For an increasing progression-free set $x_0,\ldots,x_{c-1}$, the consecutive ranks $j,\ldots,j+t-1$ can be translated into a positive interval of length $x_{j+t-1}-x_j+1$. A second construction uses a window of $t$ high points and an invertible affine image of $S$, with representatives $s_0<\cdots<s_{1609}$. Write $w$ for the translated high-window length. Keeping all low digits except in the last high row, where we keep the first $v$, gives

$$
\text{cardinality}=1610(t-1)+v,\qquad
\text{largest positive coordinate}\le m(w-1)+s_{v-1}+1 .
$$

The certificate adds 39 consecutive windows and four products to the 262 parent rows and the earlier 556564-point set. Sort all witnesses by interval length. If the previous rows cover the sizes $1,\ldots,T$, a new row of cardinality $c>T$ and width $w$ extends coverage to $c$ whenever $w^{195}\le(T+1)^{292}$. Indeed every intermediate cardinality is attained by a subset of that row. Exact integer comparisons extend coverage through $51\,718\,605\,749\,551\,104$.

For the remaining sizes use Anderson’s strong cyclic alphabet of $d=447000576$ digits modulo $M=8649755859375$. It is the energy-26 layer of eleven eight-position coordinates in base 15. The bounded digits force the midpoint relation coordinatewise, and strict convexity of the sum of squares forces all three equal. The finite checker counts the digits and verifies $M^{195}\le(d-64)^{292}$. With $h=\lceil n/d\rceil$, whenever $64h\ge d-1$ one has $(d-64)h\le d(h-1)+1\le n$. Above the verified range, $h<n$ and this condition holds. By strong induction a progression-free high set of $h$ points fits in length $h^{292/195}$. Multiplying by the cyclic alphabet gives at least $n$ points in length at most $M h^{292/195}\le n^{292/195}$. Take any $n$ of them. Finally $n=\lfloor N^{195/292}\rfloor$ puts all points in $[1,N]$. [Parent induction and digit data](https://github.com/connoranderson/open-math-agents/blob/5650e70a91a0e053a4da46073b6b05ad0d031622/research/erdos-142/wroblewski-599-400/certificate.json)

## Reproduction

From the root of the research checkout, run

~~~sh
python3 tools/erdos142/check_uniform_crops.py
~~~

The standard-library checker downloads and authenticates the pinned parent certificate by its SHA-256 digest. It reconstructs the sorted rows by exact rank queries, checks the progression conditions on the component sets, replays every interval comparison and verifies the induction. A local copy of the same parent JSON works with the optional argument below. The second checker uses NumPy to materialize every supplemental window and product and compare its cardinality and actual endpoint with the certificate. The last command reconstructs the 345-point high set from W32. None of the three commands uses randomness.

~~~sh
python3 tools/erdos142/check_uniform_crops.py --parent-certificate /path/to/certificate.json
python3 tools/erdos142/check_uniform_crops_expanded.py /path/to/certificate.json
python3 tools/erdos142/search_high345.py /path/to/certificate.json
~~~

The two programs check the new bound in integer arithmetic. The earlier $400/599$ theorem also has an end-to-end Lean proof. [Rank verifier](../tools/erdos142/check_uniform_crops.py) · [Independent coordinate verifier](../tools/erdos142/check_uniform_crops_expanded.py) · [Earlier Lean theorem](../tools/erdos142/ZeroFiberUniform.lean)
