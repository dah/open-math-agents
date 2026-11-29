# The exact odd-step extremum at every length one above a power of two

Fix $P=2^t\ge4$ and $K=P+1$. Let $H(N)$ be the largest number of sites in $[0,N)\cap\mathbb Z$ avoiding a $K$-term progression of positive odd step. Write $a$ for the smallest prime factor of $K$, allowing $a=K$ when $K$ is prime. Put $N=Pq+r$, $0\le r<P$. Then

$$
\begin{aligned}
H(N)&=N-\lfloor N/K\rfloor &&(1\le N\le aP),\\
H(N)&=N-q+\mathbf 1_{r=0}+\mathbf 1_{r=1,\ 2\mid q}
 &&(N>aP).
\end{aligned}
$$

Thus for example $H(13)=11$ and $H(19)=16$ for five terms. For nine terms the switch is at $N=24$, and for seventeen terms it is at $N=272$. Together with the earlier odd-prime-power and three-term formulas this determines the exact prime-unit-step deletion problem for every prime power and every interval length. These deletion densities control a residue-class construction for the ordinary Erdős extremum. [Previous density theorem and the other exact cases](prime-unit-steps.md) · [Application to ordinary progressions](uniform-doubling.md#longer-progressions)

## The first change of step

If $N\le aP$, any permitted step satisfies $d\le(N-1)/P<a$, hence is prime to $K$. Every $K$-term progression with that step visits every residue modulo $K$. Omit a least occupied residue class to attain the first formula. Partition into disjoint intervals of length $K$ and a final remainder for the reverse inequality.

At $N>aP$ the lower bound in the second line comes from residues modulo $P$. Every odd step visits all $P$ residues in its first $P$ terms. Omitting a least populated class gives $N-q$ sites. At $r=0$ omit the zero class and restore the point zero. An odd-step progression through zero would also contain a different multiple of $P$. At $r=1$ omit the zero class and restore both endpoints $0,Pq$. A surviving progression must have both endpoints and step $q$, so the restoration gives an extra point when $q$ is even.

## Holes at composite lengths

Assume $K$ is composite. Since it is odd, $3\le a\le K/3$. Take the $s$ holes of a permitted set, together with exterior holes at $-1$ and $N$. Write $g_1,\ldots,g_m$ for the consecutive gap lengths, $m=s+1$. Each is at most $K$ by step one, and they sum to $N+1$. Each interval between holes of the same residue modulo $a$ containing no further hole of that residue has length at most $aK$ if all sites outside $[0,N)$ are also declared holes, by step $a$.

First $m\ge a+1$ when $N>aP$. For $m<a$, the upper bound $mK$ for $N+1$ is too small. If $m=a$, put $D=aK-N-1\ge0$. We have $D\le a-2$. The $j$th internal hole has position $-1+jK-U_j$ with $0\le U_j\le D$, by writing the gaps as $K-u_i$ and summing their nonnegative deficits. No internal hole can be zero modulo $a$ since $a\mid K$. Yet $0,a,\ldots,Pa$ is a progression in the interval, a contradiction.

For every internal maximum gap $g_i=K$, choose a window of $a+1$ consecutive gaps in which $g_i$ is neither the first nor the last. Such a window exists since $m\ge a+1$. Its $a$ internal holes include both endpoints of $g_i$, of the same residue modulo $a$. At least one residue is missing from those internal holes. The physical span of the window is therefore at most $aK$, by the step-$a$ bound (or by counting the sites of that residue in the open interval). Put $u_j=K-g_j$ and $v_j=(u_j-1)_+$. We have

$$
\sum_{\rm window} u_j\ge K,\qquad
\sum_{\rm window} v_j\ge K-a.
$$

The second inequality uses $u_i=0$ so that at most $a$ terms can contribute the first unit each. A gap $j$ can occur in such windows for at most $2a-1$ choices of internal maximum $i$, since $|i-j|\le a-1$. If $R$ is the number of internal maximum gaps and $S=\sum_jv_j$, then

$$
(K-a)R\le(2a-1)S.
$$

Here $K-a\ge2a>2a-1$. The deficit $S$ therefore pays for all internal maximum gaps, with a strict surplus if $R>0$. Only the two end gaps can give an uncompensated excess over $P=K-1$. We conclude $N+1\le P(s+1)+2$, and equality requires both end gaps to be $K$ and all internal gaps to be $P$.

For $r=0$ the inequality forces $s\ge q-1$, and for $2\le r<P$ it forces $s\ge q$. When $r=1$, the only possible saving is equality at $s=q-1$. Its gap structure puts exactly the internal multiples $P,2P,\ldots,(q-1)P$ among the holes. For odd $q$, the progression $0,q,\ldots,Pq$ misses all of them, since $P$ is a power of two. This completes the composite case using only steps $1,a$ and, for that endpoint exception, $q$.

## Prime lengths at least seventeen

Now suppose $K=P+1$ is prime and $K>5$. The exponent $t$ is even, since odd $t>1$ would make $3\mid 2^t+1$. Hence $K\equiv2\pmod3$ and $K\ge17$. We use only the odd steps $1,3,K$, with $q$ additionally used for the endpoint exception. The proof that $m\ge a+1$ above applies also to $a=K$ at $N>KP$. Keep $u_j=K-g_j$, and call a zero of $u$ a maximum gap. Write $W(J)=\sum_{j\in J}(1-u_j)$ for the excess over spacing $P$ in a consecutive block of gaps. We will show that $W\ge2$ for the whole word is possible only if the two end gaps are maximum and all others equal $P$.

**A local bound.** In any block containing a maximum gap strictly inside, if its physical length is greater than $K^2$, then $\sum u_j\ge c:=2K-5$. The internal hole positions must meet all $K$ residue classes modulo $K$, since an open integer interval of length greater than $K^2$ has at least $K$ sites of each residue, and step $K$ is forbidden.

If some four consecutive gaps in the block have $\sum u_j\ge K$, remove these four. In either remaining end segment the total number of distinct hole residues modulo $K$ is at most one plus the sum of its $u_j$: from one hole to the next the residue changes by $-u_j$. The removed segment adds at most its three internal holes to this count. Even an empty end segment may be counted with its single boundary hole. Thus reaching all $K$ residues requires at least $K-5$ more deficit outside these four gaps.

Otherwise every four consecutive gaps have physical span $>3K$, so their three internal holes meet all three residues modulo three. The two gaps joining these holes must therefore have the same nonzero residue modulo three. It follows along the block that all its internal gaps have the same residue as the internal maximum, namely $K\bmod3$. All internal $u_j$ are multiples of three. The internal hole positions can visit at most $1+\sum u_j/3$ residues modulo $K$, giving $\sum u_j\ge3(K-1)\ge c$. A block of physical length $>K^2$ has more than four gaps here.

In particular a block of at least $L:=K+2$ gaps containing an internal maximum always has $\sum u_j\ge c$. If its sum were smaller, its span would be at least $(K+2)K-(2K-6)>K^2$. The same conclusion holds for a block of $K+1$ gaps if $W\ge2$, since then $\sum u_j\le K-1$.

Assume henceforth $W\ge2$ for the whole word, so $D:=\sum u_j\le m-2$. If there is no internal maximum, the claim follows by summing the individual gaps. We exclude an internal maximum in each possible range of $m$.

* For $K+1\le m\le2K-4$, the local bound would give $D\ge2K-5>m-2$.
* For $2K-3\le m\le2K+3$, use a left window of length $L$ and a right window of length $L$ enlarged if necessary to make their overlap at least two gaps. Then the overlap length is $v=\max(2,2L-m)$, and the right window has length at most $L+1$. Every internal maximum lies internally in at least one window. If both windows contain an internal maximum, each exclusive arm has deficit at most $b=m-2-c=m-2K+3$. Counting residues on the arms and then the $v-1$ internal overlap holes gives at most $2b+v+1\le15<K$ distinct residues modulo $K$. But the whole span is $mK-D>K^2$. If only one window contains an internal maximum, the exclusive arm outside it still has deficit at most $b\le6$. Every gap there, except possibly the outermost, is internal to the other window and has $u_j\ge1$. This gives at least $m-(L+1)-1\ge K-7>6$, again impossible.
* For $2L\le m\le 2(2K-6)$ partition into two blocks with lengths in $[L,2K-6]$. For $3L\le m\le3(2K-8)$ use three with lengths in $[L,2K-8]$. Every block without an internal maximum has excess at most two. A block with an internal maximum has excess at most $-1$ in the two-block case, or $-3$ in the three-block case, by the local bound. One such block already makes $W\le1$. If none exists, the entire word has at most six maximum gaps. Then $\sum_j(u_j-1)_+\le4$ because $W\ge2$. Around any internal maximum choose a length-$L$ window with that gap internal. Its deficit is at most $L+4=K+6<2K-5$, contradicting the local bound.
* For every integer $j\ge4$ we can cover $jL+2\le m\le j(2K-8)-2$. Put $U=2K-8$. Partition the word into $j$ blocks of lengths in $[L,U]$, with the first at most $U-2$ and the last at least $L+2$. All integer totals in the displayed range are attainable since sums of consecutive integer intervals form a consecutive interval. Form a second partition by moving every internal cut two gaps to the right. Its block lengths also lie in $[L,U]$. In either partition a block with an internal maximum has excess at most $-3$. Every other block can contribute at most one per maximum at its ends. Across both partitions, contributions at the two global ends amount to at most four. A maximum at an internal cut on either side of that cut lies strictly inside a block of the other partition. Charge its unit to that block. Each block can receive at most two charges, since at most one cut of the other partition is close enough to place either adjacent gap strictly inside it. In particular the global first and last blocks also satisfy this bound. Thus $2W$ is at most four minus the total number of blocks having an internal maximum. Every maximum internal to the whole word is internal in at least one partition, because their internal cuts are two gaps apart and their blocks have length at least $L$. Consequently such a maximum implies $W<2$.

These ranges exhaust $m\ge K+1$. The two- and three-block ranges touch or overlap because $4K-12+1\ge3K+6$. The three-block range reaches the start of the four-block range since $6K-24+1\ge4K+10$. Successive ranges for $j\ge4$ overlap or touch since $j(K-10)\ge K+5$. All comparisons hold already at $K=17$.

We have proved the same $N+1\le P(s+1)+2$ bound and the same rigidity at equality as in the composite case. The identical endpoint argument therefore proves the second formula at every prime length $K\ge17$.

## Five terms

For $K=5$ keep just steps $1,3,5$ at first. For a binary word of length $n$ score $4|A|-3n$, with a one denoting membership in $A$. For each suffix of 20 bits, padded initially with zeros, record the best attainable score and the number of ways to attain it, clipped at two. An unreachable suffix has zero ways. Appending a zero subtracts three. Appending a one adds one, and is allowed exactly when for each $d=1,3,5$ at least one of the four positions $d,2d,3d,4d$ back is zero. For each new suffix keep the larger of the two predecessor scores and add clipped counts on ties.

The finite calculation gives score $1$ at $n=21$. For $22\le n\le65$ the best scores at residues $0,1,2,3$ modulo four are respectively $4,5,2,3$. In this range the best word is unique whenever $n\equiv1\pmod4$. All $2^{20}$ entries, including their clipped counts, agree at $n=61$ and $n=65$. Since the transition is time independent, both the bounds and the uniqueness statement continue indefinitely. The initial range $n\le20$ was already settled by the first formula.

This gives the required upper bound directly at $n=21$ and at residues $0,2,3$. For $n=4q+1\ge25$, the word whose only holes are $4,8,\ldots,4(q-1)$ attains the short-step score five. Indeed, any odd-step progression of length five avoiding the holes would join $0$ to $4q$ at step $q\ge6$. By the verified uniqueness it is the only word attaining that score. When $q$ is odd, allowing the full set of forbidden steps eliminates this word. This gives the second formula for all $n>20$.

The certificate uses the standard Rust library. From the repository root run

~~~sh
rustc --edition=2021 -O tools/erdos142/five_unit_steps.rs -o /tmp/erdos142_five_unit_steps
/tmp/erdos142_five_unit_steps
~~~

The checker compares every array entry directly and also verifies the small-interval formula on the same automaton. [Finite-state certificate](../tools/erdos142/five_unit_steps.rs)

A separate integer enumeration verifies 926 interval extrema for $P=4,8,16,32,64$, including selected lengths above the seventeen-term switch. It generates every complement of a set one over the proposed maximum whose consecutive gaps already obey the step-one constraint. Bit shifts test the 6,529,896 remaining candidates for all odd steps. The same script verifies 4,845 short residue configurations and 2,404 pairs of interval partitions from the proof. Run `python3 tools/erdos142/check_even_unit_steps.py`. [Independent enumeration](../tools/erdos142/check_even_unit_steps.py)
