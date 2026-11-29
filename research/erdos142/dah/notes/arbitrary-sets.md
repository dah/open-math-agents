# Comparing arbitrary integer sets with the interval

Let $\phi_k(n)$ be the minimum, over all $n$-element sets of integers, of the largest size of a subset containing no nonconstant $k$-term arithmetic progression. Write $F_k(n)=r_k(n)$ for the corresponding interval extremum. For $k\ge3$ and every $n\ge1$,
$$
 \phi_k(n)\ge \left(\frac14-\frac1{64(k-1)}\right)F_k(n).
$$
For three terms the factor is $31/128$. For long progressions the interval and arbitrary-set problems have the following stronger uniform comparison:
$$
 1-O(k^{-1/2})\le\inf_{n\ge1}\frac{\phi_k(n)}{F_k(n)}\le1.                       \tag{1}
$$
Semchankau proved the factor $1/4-o(1)$ along an infinite sequence of lengths at each fixed $k$. The fixed-length estimates below also give factors greater than $1/4$ on almost all logarithmic scales when $k\ge5$. These comparisons leave the value of the interval extremum open. [Semchankau, Theorem 1](https://arxiv.org/abs/2010.04490) · [Earlier comparison and arbitrary-host bounds, O'Bryant](https://arxiv.org/abs/0912.1494)

## A finite bound at every size

Take an arbitrary $n$-point set $X\subset\mathbb Z$ and an extremal $k$-free $A\subset[1,n]$. Choose independent uniform $\theta,\eta$ on $\mathbb T=\mathbb R/\mathbb Z$ and send $x$ to $t_x=x\theta+\eta$. Retain the points whose images lie in the open intervals of length $w=1/(4n)$ centered at $a/(2n)$ for $a\in A$. The expected number retained is $n|A|w$.

Any surviving progression is contained in just one interval. For each adjacent triple its three labels have integer midpoint defect congruent, modulo $2n$, to an error of magnitude strictly below one. The label defect has magnitude at most $2(n-1)$, so it vanishes. The labels therefore form an ordinary progression in $A$ and must all coincide.

For any given increasing progression of $X$, its initial image and modular step are independent and uniform. This follows because the step is a nonzero integer times $\theta$ and the start has the independent translation $\eta$. The probability that all its images lie in one specified interval of length $w$ is $w^2/(k-1)$. Rotate the interval to $(0,w)$. All its internal progressions lift ordinarily because $2w<1$. Integrating the possible starting length $w-(k-1)|d|$ over $|d|<w/(k-1)$ gives the claimed probability.

The number of increasing $k$-progressions in $X$ is at most the number of increasing triples, by keeping the first three entries. A midpoint at position $i$ in the sorted set can pair at most $\min(i-1,n-i)$ points on its two sides. Summing gives at most $\lfloor(n-1)^2/4\rfloor$. Deleting one point of each surviving progression therefore leaves a $k$-free subset of expected size at least
$$
 |A|\left(nw-\left\lfloor\frac{(n-1)^2}{4}\right\rfloor\frac{w^2}{k-1}\right).
$$
This proves the first estimate, including $n<k$.

## Compressing long progressions with two circle coordinates

Suppose $T\subset\mathbb T$ has measure $s$ and $u(t)=\{bt-\alpha\}\in[0,1)$, for a positive integer $b$ and a phase $\alpha$. Suppose the $u$-coordinates of every modular $k$-term progression contained in $T$ form an ordinary real arithmetic progression. For any positive integers $M,m$ one then has
$$
 \phi_k(n)\ge\left(s^2n-\frac{n(n-1)}{2M}\right)\frac{F_k(m)}{m+M}.               \tag{2}
$$
Choose $\theta,\eta$ as before and an independent uniform $\xi\in\mathbb T$. For every $x\in X$ put $t=t_x$ and $v=(M/b)u(t)+\xi\pmod1$. Keep $x$ when $t,v\in T$. The expected number kept is $s^2n$. Give it the integer label
$$
 z(x)=\lfloor M u(t)+b\xi-\alpha\rfloor-\lfloor b\xi-\alpha\rfloor\in[0,M].
$$
This is $M u(t)-u(v)$ plus a constant independent of $x$, by the formula for $u(v)$. Along any input progression that survives, the $u(t)$ form a real progression, hence the $v$ form a modular progression, hence the $u(v)$ form a real progression. Its integer labels are therefore in ordinary arithmetic progression.

For distinct $x,y$, the pair $t_x,t_y$ is uniform on $\mathbb T^2$. Indeed its first coordinate is uniform independently of $\theta$ and its difference is $(y-x)\theta$. Consequently $u(t_x)$ and $u(t_y)$ are independent uniform on $[0,1)$ before retention. Conditional on $\xi$, each label has atoms of probability at most $1/M$. Two labels coincide with probability at most $1/M$, including before testing retention. Remove all but one representative per occupied label at a cost of at most the number of colliding pairs. Some choice then retains at least the parenthesized quantity in (2) with distinct labels.

Translate all labels by an integer chosen uniformly from $[1-M,m]$, which contains $m+M$ integers. Every label lands in a fixed maximum $k$-free subset of $[1,m]$ with probability exactly $F_k(m)/(m+M)$. Retaining those hits proves (2) because distinct labels of any surviving progressions would form a nonconstant progression in the target.

On a set of dyadic shells of density one this gives $\phi_k(n)\ge(s^2-o(1))F_k(n)$ for each fixed $k$. Take $2^j\le n<2^{j+1}$, $M=jn$, and $m=j^2 n$. The translated-window estimate for the densities of $F_k(2^j)$ implies $F_k(m)/m=(1+o(1))F_k(n)/n$ on these shells. Explicitly, control $d_{j-h}/d_{j+h}$ with $h=\lceil8\log_2(2+j)\rceil$ using the overlap bound of the counting proof. Tiling the larger dyadic interval by $m$-blocks and the $n$-interval by smaller dyadic blocks makes the endpoint errors $o(1)$. The known circle lifts give $s^2=16/49$ for $k=5,6$, $81/196$ for $k=7,8$, and $4/9$ for $k\ge9$. At $k=3,4$ one may use a single arc of length $1/2$. [Circle lift certificates](long-torus-lower-bound.md#three-interval-certificates-over-the-real-circle) · [Overlapping-window estimate](counting-on-most-scales.md#charging-the-excess-to-the-loss-in-extremal-density)

## Deleting cells to lift long progressions

For sufficiently large $k$, choose a power of two $Q$ with $\sqrt{k}/2<Q\le\sqrt{k}$ and let $b=\operatorname{lcm}(1,\ldots,Q)$. The elementary estimate $b\le4^Q$ follows from the binomial coefficient bound for doubling $Q$. Set $\gamma=2/Q$, $\delta=1/Q$ and take the integer $P=\lceil 4b/\delta+4Q\rceil$. First remove a closed arc of length $\gamma$ from the circle. Also remove the inverse image of the closed arc of length $\delta$ centered at zero under $t\mapsto bt$. Finally partition the circle into $P$ equal open cells, discarding their endpoints. [Bound for the least common multiple](long-torus-lower-bound.md#circle-sets-whose-measure-tends-to-one-with-k)

Consider a remaining $k$-term progression $x+jh$, $0\le j<k$, with $\|bh\|\ge\delta$. Its $k$ cells are distinct. Otherwise $\|d h\|<1/P$ for some $1\le d<k$, so $h$ is within $1/(dP)$ of a rational with reduced denominator $a\mid d$. If $a\le Q$ then $a\mid b$, contradicting $\|bh\|\ge\delta$. If $a>Q$, the first $a$ progression points lie within $1/P$ of the points of a translated regular $a$-gon, one point per vertex. A closed arc of length $2/Q$ cannot avoid them since $1/a+2/P<2/Q$. This contradicts the first removed arc.

At most $C P^2 k^4$ ordered cell sequences occur for all $x,h\in[0,1)$. Indeed the straight lines $x+jh=v/P$ in the parameter square, for integers $v$ from zero to $(j+1)P$, number $O(Pk^2)$. Their arrangement has $O(P^2k^4)$ regions, on each of which the ordered sequence is fixed. Progressions meeting cell boundaries have already been discarded. Every remaining sequence also occurs in an open region by continuity.

Delete each cell independently with probability $\tau=\log(8CP^2k^4)/k=O(k^{-1/2})$. The chance that any sequence of $k$ distinct cells survives is at most $CP^2k^4(1-\tau)^k\le1/8$. By Markov's inequality the chance of losing more than $2\tau$ in measure is at most $1/2$. Thus some deletion costs at most $2\tau$ and eliminates all remaining progressions with $\|bh\|\ge\delta$. The final set $T$ has measure at least $1-\gamma-\delta-2\tau$. On each of its progressions the successive differences of $u(t)=\{bt\}$ are all the signed representative of $bh$. Every other representative has magnitude greater than $1-\delta$, whereas all the $u$-values lie in $(\delta/2,1-\delta/2)$. This proves the required ordinary lift. The random choices here establish existence by the displayed probability bounds.

## Uniformity over all host sizes

Take a power of two $L$ with $k\le L<2k$, and in (2) put $M=Ln$, $m=L^2n$. The uniform doubling inequality
$$
 F_k(2v)\ge 2(1-2^{-\lfloor\log_2 k\rfloor})F_k(v)
$$
holds at every positive integer $v$. Iterating $2\log_2 L$ times gives
$$
 \frac{F_k(m)}m\ge(1-O((\log k)/k))\frac{F_k(n)}n
$$
by Bernoulli's inequality. Formula (2) now supplies the ratio $(s^2-1/(2L))/(1+1/L)$ times this density comparison. The preceding circle gives $s=1-O(k^{-1/2})$, proving (1). The upper bound takes $X=[1,n]$. [Prime-dilation inequality and its Lean proof](uniform-doubling.md#longer-progressions)

## Independent finite checks

Lean 4.33.1 checked the label midpoint identity for the narrow arcs and the subtraction of the two real lifts into integer labels. Both axiom reports list `propext`, `Classical.choice`, and `Quot.sound`. The measure arguments and the probabilistic existence proof are given above. [Lean declarations](../tools/erdos142/ArbitraryHosts.lean)

A separate deterministic checker computed the independence number of every nonempty subset of a 16-point interval for each $3\le k\le7$, giving 327675 comparisons with the finite lower bound. It also tested both chart selections and the resulting labels on 38092 five-term progressions with moduli 2 through 28, $1\le M\le5$ and every grid offset. Run `python3 tools/erdos142/check_arbitrary_hosts.py`. [Finite checker](../tools/erdos142/check_arbitrary_hosts.py)
