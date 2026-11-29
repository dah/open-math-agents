# Sums and differences can occupy very different fractions of the interval

Fix $k\ge3$ and any function $w(N)\to\infty$. For every sufficiently large $N$ there are $k$-term-progression-free sets $A_+,A_-\subset[0,N)$ of size at least $r_k(N)/w(N)$ such that

$$
 |A_++A_+|=(2-o(1))N,\qquad |A_+-A_+|=o(N),\qquad
 |A_--A_-|=(2-o(1))N,\qquad |A_-+A_-|=o(N).                      \tag{1}
$$

Each large operation in (1) covers all but a vanishing fraction of the $2N-1$ possible integers. In particular a comparison between the two cardinalities, even near the interval extremum in this sense, must allow ratios unbounded in either direction. This explains a limitation of using ordinary sums to estimate differences in Freiman's question. [Sumset estimates for progression-free integer sets](sumsets-and-intervals.md) · [Hegarty on sets with more sums than differences](https://arxiv.org/abs/math/0608148)

## Two finite sets of digits

Write $m=\max C$, $q=2m+1$, with $0\in C$. Use one of the following two sets.

| Desired large set | Digits $C$ | $q$ | $|C+C|$ | $|C-C|$ | Two representations with different height |
| --- | --- | ---: | ---: | ---: | --- |
| Sums | $0,1,3,4,8,9,10,11,14,17,18,19$ | 39 | 39 | 37 | $0+4=1+3=4$ |
| Differences | $0,1,2,4$ | 9 | 8 | 9 | $1-0=2-1=1$ |

In the first line the missing differences are $\pm12$. In the second line the missing sum is $7$. These small identities can be checked by listing the pairs of digits.

For a word $x\in C^t$ use its ordinary radix value $u(x)=\sum_{i=0}^{t-1}q^i x_i$, and let $h(x)=\sum_i x_i^2$. Set
$$
 B_t=\{u(x)+q^t h(x):x\in C^t\},\qquad W_t=q^t(1+tm^2).
$$
Then $B_t\subset[0,W_t)$, $|B_t|=|C|^t$, and $B_t$ is three-term-free. Indeed, an integer midpoint equality first gives a midpoint equality modulo $q^t$ between the low digits. All endpoint sums and doubled middle digits lie in $[0,2m]$, so there is no carry and $x_i+z_i=2y_i$ for every coordinate. The true equality then forces $h(x)+h(z)=2h(y)$. The identity $2(h(x)+h(z)-2h(y))=\sum_i(x_i-z_i)^2$ gives $x=z=y$.

For the chosen large operation, its low digits fill all $q$ possible values. They parametrize $q^t$ distinct residues modulo $q^t$ even for differences, where the digit range is $[-m,m]$. In the latter case adding $m\sum_i q^i$ converts the balanced words to ordinary radix words. Fix any output word. At each occurrence of the special digit in the last column, choose independently between the two listed representations. The corresponding contributions to $h(x)+h(y)$ differ by six in the first line. The contributions to $h(x)-h(y)$ differ by two in the second line. Thus an output word with $j$ special digits has at least $j+1$ different lifted outputs. Across all words there are $tq^{t-1}$ occurrences. Consequently
$$
 |B_t\mathbin{\star}B_t|\ge q^t+tq^{t-1}
$$
for the chosen operation $\star$. For the other operation $\diamond$, put $b=|C\mathbin{\diamond}C|<q$. There are at most $b^t$ low output words and at most $2tm^2+1$ high differences or sums, giving $|B_t\mathbin{\diamond}B_t|\le(2tm^2+1)b^t$.

## Using the rest of the interval

For every $H\ge8$ there is a symmetric $k$-free set $Y\subset[0,H)$ with $|Y|\gg r_k(H)$ and $|Y+Y|=|Y-Y|\gg H$. Take $h=\lfloor H/4\rfloor$ and an extremizer $Z\subset[0,h)$. Put $Y=Z\cup(H-1-Z)$. Any progression meeting both components has a crossing step larger than the diameter of either component and a step within one of them, so $Y$ is $k$-free. Interval subdivision gives $|Z|\ge r_k(H)/8$. Also the least interval supporting $|Z|$ points has length greater than $h/3$, since two separated copies of any $k$-free set of length $u$ fit in length $3u$. The projection theorem therefore gives $|Z+Z|\ge h/36$. Finally symmetry of $Y$ makes $Y+Y$ a translate of $Y-Y$. [Projection theorem with the factor twelve](sumsets-and-intervals.md#projecting-the-endpoints-of-each-midpoint-equation)

Set $Q=2W_t$, $H=\lfloor N/Q\rfloor$, and $A=B_t+QY$. It lies in $[0,N)$. Each adjacent midpoint equation of a progression in $A$ lifts first to an ordinary midpoint equality on the low digits, which are all less than $Q/2$. Hence a progression would have constant low digits and its high digits would form a forbidden progression in $Y$. The cardinality of each sumset or difference set factors into the two corresponding cardinalities, since the low output values occupy an interval of length less than $Q$. When $H\ge8$ we therefore have
$$
 |A|\gg r_k(N)\frac1{t}( |C|/q)^t,\qquad
 |A\mathbin{\star}A|\gg N,\qquad |A\mathbin{\diamond}A|\ll N(b/q)^t .
$$
For the first estimate use $r_k(N)\le\lceil N/H\rceil r_k(H)$, and for the second use $Q\asymp t q^t$ and $H\gg N/Q$.

Take $v=\min(w(N),N^{1/100})$ and choose the largest positive $t$ with $C_0t(q/|C|)^t\le v$, for a fixed sufficiently large absolute $C_0$. Both digit choices have $Q=o(N)$ in this range and $t\to\infty$. This gives a positive fraction for the large operation. At this stage the sparse operation has cardinality at most $Nv^{-c+o(1)}$, where $c=\log(39/37)/\log(39/12)$ for sparse differences and $c=\log(9/8)/\log(9/4)$ for sparse sums.

## Covering almost every output

Let $d=\lfloor\sqrt t\rfloor$, $T=3^d$ and $P=\lfloor N/T\rfloor$. In the preceding construction replace its ambient length by $\lfloor P/3\rfloor$, retaining the same $t$. Call the resulting set $F$. Its embedding in $\mathbb Z/P$ is cyclically $k$-free. In any modular progression its consecutive integer midpoint defects have magnitude less than $P$, so each vanishes. Its large operation has size at least $cP$ modulo $P$ for an absolute $c>0$, since its ordinary outputs occupy a range of length less than $P$. Its sparse operation has size $O(P(b/q)^t)$ there.

In $\mathbb Z/T$ let $J$ consist of the numbers having all $d$ ternary digits in $\{0,1\}$. This set is cyclically three-term-free. Its ordinary endpoint sums and doubled middle terms both lie in $[0,T)$, with no ternary carry. A midpoint congruence thus requires all three digits equal in every coordinate. For each $s\in J$ take an independent uniform translate $F+v_s$ in $\mathbb Z/P$ and form
$$
     A=\{s+T x:s\in J,\ 0\le x<P,\ x\bmod P\in F+v_s\}\subset[0,N).
$$
Any ordinary $k$-progression in $A$ would have constant tags by reduction modulo $T$, and its high digits would give a cyclic progression in the corresponding translate of $F$. Thus $A$ is $k$-free. Its size is $2^d|F|$ in every outcome. For each pair of tags, the sparse modular operation is a translate of $F\mathbin{\diamond}F$. There are at most two ordinary lifts per modular output. Hence $|A\mathbin{\diamond}A|/N\ll(4/3)^d(b/q)^t$.

For a fixed tag sum $r$, the number of ordered pairs producing $r$ is $2^j$, where $j$ counts the ones in its ternary expansion. If $j>0$, the unordered pairs are disjoint and there are $2^{j-1}$ of them. For a tag difference $r$, write its unique balanced ternary word. There are $2^j$ ordered pairs, with $j$ now counting zero digits. For $r\ne0$, the resulting edges have maximum degree two since each tag has at most one incoming and one outgoing partner. As $T$ is odd there is no edge repeated in reverse orientation. Greedy selection gives at least $2^j/3$ disjoint pairs. For a uniform $r$ either digit count has law $\mathrm{Bin}(d,1/3)$. Except for a fraction $O(e^{-d/24})$ of tag residues, the chosen large operation has a matching of at least $2^{d/6}/3$ pairs of different tags. This exceptional fraction includes $r=0$ for differences.

Write $\epsilon=2^{-d/12}$. Consider an ordinary target $z$ of the large operation on $[0,TP)$ at distance at least $\epsilon TP$ from both ends of its possible range. For each matching pair $(s,s')$ with the correct output tag, the required high-digit sum or difference is $h=(z-(s\mathbin{\star}s'))/T$. At least $\epsilon P-2$ first digits $x\in[0,P)$ have a partner $y\in[0,P)$ with the desired ordinary output $h$. The probability that the modular target is available is $|F\mathbin{\star}F|/P\ge c$. Conditional on $v_s\mathbin{\star}v_{s'}$, choose a fixed representation of the target in the translated modular sum or difference. Its first lifted digit is uniform on $[0,P)$ because $v_s$ is still uniform. Consequently this tag pair covers $z$ as an ordinary output with probability at least $c\epsilon/2$ when $\epsilon P\ge4$. Different pairs of the matching use independent translations. The probability of missing such a $z$ is at most $\exp(-c\epsilon 2^{d/6}/6)$.

Averaging over $z$ includes a fraction $O(\epsilon)$ of boundary targets and $O(e^{-d/24})$ with exceptional tags. There are only $O(T)$ further targets between the ranges for $TP$ and $N$. Thus some choice of shifts misses $O(N e^{-c_0d}+T)$ targets, for an absolute $c_0>0$.

Finally choose $t$ as the largest positive integer with $C_0t(q/|C|)^t(3/2)^{\sqrt t}\le v$, with $v=\min(w(N),N^{1/100})$ as above. Then $Q=o(P)$, $\epsilon P\to\infty$ and the interval subdivision bound $r_k(N)\ll 3^d r_k(\lfloor P/3\rfloor)$ gives $|A|\ge r_k(N)/w(N)$. Since $d=o(t)$, the exponent $c$ for the sparse operation is unchanged. The fraction missed by the large operation is $O(\exp(-c_1\sqrt{\log v}))$ for some absolute $c_1>0$. This proves (1).

## Verification

Lean verifies that an integer midpoint in the graph of the quadratic height forces equality of all three digit words, for arbitrary word length and any radix with $0\le2x_i<q$. It also checks the four finite sumset and difference-set cardinalities in the table. Run `lake env lean /absolute/path/to/SumDifferenceDigits.lean` in the pinned formal-conjectures checkout. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](../tools/erdos142/SumDifferenceDigits.lean)

Run `python3 tools/erdos142/check_sum_difference_tags.py`. It exhausts 90,784 pairs of graph points and 8,940 attainable output words on the listed digit tests. It also checks all 6,558 tag fibers at lengths one through seven, and verifies the ordinary-lift probability bound on all 1,972 shift pairs in three small cyclic groups. Seed 142 is used only for the last three assembled examples. [Python checker](../tools/erdos142/check_sum_difference_tags.py)
