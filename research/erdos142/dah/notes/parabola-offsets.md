# Progression-free sets with a matching at every short shift

28 November 2026. Write $F(n)=r_3(n)$ and $L_n=\log(n/F(n))$. For a positive integer $h$, let $\nu_h(A)$ be the maximum number of vertex-disjoint supports of equations $|x+z-2y|=h$ in $A$. Repetitions inside one equation are allowed. When $h$ is odd, a matching of size $m$ forces at least $m$ individual deletions from $2A\cup(2A+h)$ to make that union progression-free. [Two-copy argument](offset-matchings.md)

## An integer construction

For every prime $p\ge5$ there is an explicit three-term-progression-free set $D\subset[0,150p^2)$ of size $32p$ such that

$$
\nu_h(D)\ge (p-3)/18 \qquad (1\le h\le p^2).
$$

The construction uses two copies of the parabola $C=\{(v,v^2):v\in\mathbb F_p\}$. A midpoint equation in $C$ implies $x+z=2y$ and $x^2+z^2=2y^2$, hence $2(x-y)^2=0$ and $x=y=z$. For $(s,t)\in\mathbb F_p^2$ with $s\ne0$, put

$$
b=(t-u^2-(s-u)^2)/(2s),\qquad (x,y,z)=(b+u,b,b+s-u).
$$

These $p$ ordered triples on the parabola have vector defect $(s,t)$. Only $u=0,s,s/2$ can repeat a row. For each of the three roles the map from $u$ to the row is quadratic with nonzero leading coefficient $-1/s$. Each row occurs at most twice in each role. Starting with $p-3$ distinct-row triples, choosing one and removing all triples sharing any of its rows removes at most $3\cdot 6=18$ ordered triples. This produces at least $(p-3)/18$ disjoint supports. [Field identities and fibre bound in Lean](../tools/erdos142/ParabolaOffsets.lean) · [Bounded-degree matching lemma in Lean](../tools/erdos142/OffsetMatching.lean)

Let $E=\{0,1,3,4\}$. It is three-term-free and $E+E-2E=[-8,8]\cap\mathbb Z$. For a parabola point take its coordinates $(v_1,v_2)$ in $[0,p)$ and form the integers

$$
(v_1+pe)+10p(v_2+pf),\qquad e,f\in E.
$$

Include all these integers in $D$. Also include the same construction with the coordinates interchanged and with $100p^2$ added to every point. Each part has $16p$ points and diameter less than $50p^2$. A midpoint equation cannot mix the parts because its untagged defect has absolute value less than $100p^2$. Inside one part the low-digit defect has absolute value less than $10p$. Both coordinate defects must therefore vanish separately. Reduction modulo $p$ forces identical parabola rows, and the three-term-free digit set then forces identical lifts. This proves that $D$ is progression-free.

For $1\le h\le p^2$ choose the nearest integer $t$ to $h/(10p)$, and put $s=h-10pt$. Then $|s|\le5p$ and $0\le t<p$. If $s\not\equiv0\pmod p$, use the parabola matching for $(s,t)$ modulo $p$. If $s\equiv0$ and $t\ne0$, use the transposed copy and interchange the target coordinates. Within either copy the two ordinary coordinate defects $d_1,d_2$ of the chosen representatives satisfy $|d_i|<2p$. The correction digits $(s-d_1)/p$ and $(t-d_2)/p$ are integers in $[-8,8]$. Choose their three lifts from $E$ independently in each coordinate. The resulting integer equation has defect exactly $h$. Disjoint original rows give disjoint lifted supports. In the remaining case $t=0$ and $p\mid s$. Use each base row separately with low lift defect $s/p$ and all high lifts zero, producing $p$ disjoint supports.

## Consequence at the density of extremal sets

Take a maximizing $R\subset[0,n)$, choose $p$ between $\exp(\sqrt{L_n})$ and $2\exp(\sqrt{L_n})$ for large $n$, and put $B=300p^2$, $N=Bn$. Form

$$
A=\{Br+d:r\in R,\ d\in D\}.
$$

The lower-digit defect has absolute value less than $B$, so this set is three-term-free and $|A|=32pF(n)$. Partitioning $[0,N)$ into $B$ intervals of length $n$ gives $F(N)\le BF(n)$. In particular

$$
 L_n\le L_N\le L_n+\log(300p/32),\qquad
 \log(F(N)/|A|)\le\log(300p/32).
$$

Roth's theorem gives $L_n\to\infty$. Thus $\log(N/|A|)/L_N\to1$ and $\log(F(N)/|A|)\le(1+o(1))\sqrt{L_N}$. Every shift $1\le h\le p^2$ has a disjoint matching of size at least $|A|(1-3/p)/576$, by using the matching separately in every occupied upper row. Here $\log(p^2)=(2+o(1))\sqrt{L_N}$. The same argument permits $\log p=g(L_n)+O(1)$ for any $g(L)\to\infty$ with $g(L)=o(L)$, at additive cost $g(L_n)+O(1)$ in log density.

Consequently, having the correct leading logarithm of extremal density permits examples where **every** odd shift in this growing range forces deletion of a fixed positive fraction in the two-copy construction. Whether one can find an exceptional shift for a set of size $(1-o(1))F(N)$ remains open.

Using these configurations as outer rows for independent affine copies of the team's sets strengthens the range to every $h\le N/1000$ at each sufficiently large $N$. [Linear-range result](matchings-at-linear-shifts.md)

The checker verifies the entire integer set is progression-free and constructs and checks a disjoint matching at every single shift. Run `python3 tools/erdos142/parabola_offsets.py --max-prime 47`. For $p=47$ it checks all 2,209 shifts on 1,504 points. The smallest matching returned has six supports. These are witnessed matchings and can be smaller than the maximum. [Reproducible checker](../tools/erdos142/parabola_offsets.py)
