# Extremal sizes when the forbidden difference is prime to a fixed prime

Fix a prime $p$, let $P=p^t$ with $t\ge1$, and put $k=P+1$. Write $H(N)$ for the maximum size of $A\subset[0,N)$ avoiding all $k$-term progressions of positive common difference $d$ with $p\nmid d$. For positive $N=Pq+r$, $0\le r<P$, the following hold.

* If $P$ is odd or $P=2$, there is an exact finite formula
  $$
  H(N)=N-q+\mathbf 1_{r=0}
       +\mathbf 1_{r=1,\ q>0,\ p\mid q}.
  \tag{1}
  $$
* For every $P$, including every power of two, we have
  $$
  (1-1/P)N\le H(N)\le (1-1/P)N+
       O_P\!\left(N\frac{\log\log N}{\log N}\right) .
  \tag{2}
  $$

The remaining powers of two now have an exact two-part formula at every interval length. [Odd-step counting theorem](even-prime-unit-steps.md)

For instance, forbidding three-term progressions of odd step on $[0,12)$ allows seven elements. The ordinary three-term extremal function forbids even steps too. The connection with the integer problem is an exact limitation on the construction that fills $p$ residue classes and then uses a translated set to remove all steps prime to $p$. At $k=p^t+1$ the largest possible asymptotic density of any such set is $1-1/p^t$. Deleting one residue modulo $p^t$ attains it. The formulas above allow the set used for deletion to depend on the interval length. [Dilation construction for the ordinary extremal function](uniform-doubling.md#longer-progressions)

## Constructions

Omitting a least populated residue class modulo $P$ costs $q$ points. Every $P$ consecutive terms of a progression with $p\nmid d$ visit all residues. When $r=0$, omit the class of zero and restore the point zero. Every progression using zero must start there, and its last term would be a different multiple of $P$. When $r=1$, the endpoints are $0,Pq$. Omit the class of zero and restore both endpoints. A progression through a restored point would have to join the two endpoints and have step $q$. This gives the claimed extra point when $q>0$ and $p\mid q$.

## Three terms with odd step

Let $P=2$ and call the members of $A$ in its four residue classes $A_0,\ldots,A_3$. If $A_0$ and $A_2$ are both nonempty, the odd midpoints of a member of each are all missing. Their number is at least $|A_0|+|A_2|-1$, since two nonempty sets of integers have a sumset of size at least the sum of their sizes minus one. This last inequality follows by increasing the first summand through its set with the second fixed at its minimum, then increasing the second with the first fixed at its maximum. In this case $|A|\le\lfloor N/2\rfloor+1$. Likewise, if $A_1$ and $A_3$ are nonempty, at least $|A_1|+|A_3|-1$ even points are missing, all strictly between two odd endpoints.

For even $N$ either bound gives $|A|\le N/2+1$. If each parity occupies at most one class modulo four, counting its available sites gives the same bound. For $N=2m+1$ the second bound gives $m+2$. If $m$ is odd and the even terms occupy only one class modulo four, at least one of $0,2m$ is also missing. This missing endpoint is additional to the even midpoints just counted. If both parity classes each occupy at most one class modulo four, their combined capacity is at most $m+1$ when $m$ is odd and at most $m+1$ when $m$ is even. For $N=1$ the size is one. These estimates and the constructions give (1).

## Odd prime powers at every interval length

Suppose $P\ge3$ is odd. Steps one and two are forbidden, so extend the interval word by holes at every integer outside $[0,N)$. Write $s$ for the number of holes inside. Consecutive holes are at distance at most $P+1$. In either parity the distance between consecutive holes of that parity is at most $2(P+1)$.

Consider the $s+1$ gaps between consecutive holes, from the hole at $-1$ through the one at $N$. Their lengths sum to $N+1$. A gap of length $P+1$ has same-parity endpoints, so its neighbors on the left and right have lengths $u,v$ with
$$
 u+v\le P+1.
$$
Indeed the nearest opposite-parity holes on either side are at least $u+(P+1)+v$ apart. This applies also at the two ends using the exterior holes. In particular no two maximum gaps are adjacent.

For each internal gap of length $P+1$, charge half of each neighboring deficit $P-u,P-v$ to it. These are nonnegative and their sum before halving is at least $P-1$. Each deficit can pay at most twice this half charge over the whole word. Thus an internal maximum gap receives at least $(P-1)/2\ge1$, enough to offset its unit excess over $P$. The first and last gaps can each contribute at most one uncompensated unit. We obtain
$$
 N+1\le P(s+1)+2. \tag{3}
$$

For $r=0$ this forces $s\ge q-1$ and for $r\ge2$ it forces $s\ge q$. At $r=1$ the possibility $s=q-1$ requires equality in (3). For $q=1$ a hole is required by step one. For $q\ge2$ equality requires each end gap to be $P+1$. If $P\ge5$ the charge to any internal maximum gap exceeds one, giving strict inequality. Thus every internal gap is $P$.

For $P=3$, assume there is an internal gap of length four and take the first. Its left neighbor must have length three. Any deficit there could only be half used, since there is no preceding internal gap of length four. Equality now forces its right neighbor to have length one. Both halves of that deficit must be used, so the next gap has length four, followed by one of length three. In particular the gaps include $3,4,1,4,3$. Write $a,a+4,a+5,a+9$ for the holes spanning the middle three gaps. The points $a-2,a+2,a+6,a+10$ lie strictly inside the covered span and are occupied. They give a four-term progression of step four, which is prime to three. This excludes the extra equality case.

Consequently in every equality case with $q\ge2$ the holes must be $P,2P,\ldots,(q-1)P$. If $p\nmid q$ the progression $0,q,2q,\ldots,Pq$ avoids all these holes, ruling out equality. This completes (1).

## A finite density increment for every prime power

Write $b=1-1/P$ and $\delta_N=H(N)/N$. Use the second term as the pin of a progression. Its other offsets, in units of the common difference, are $J=\{-1,1,\ldots,P-1\}$. Set
$$
 M=p\,\mathrm{lcm}(1,2,\ldots,P-1),\qquad m=M/P.
$$
The $p$-part of $M$ is precisely $P$, and $M/j$ is an integer divisible by $p$ for every $j\in J$.

Take an extremizer $A$ and extend its indicator by zero. Choose a root $U$ uniformly in $[0,N)\cap\mathbb Z$. In the row $U+mi$, $0\le i<B$, look for any occupied pin $U+x$ with $P\mid i$, so $M\mid x$. Let $\pi$ be the probability that the row has no such pin. Each row has at most $H(B)$ occupants because $m$ is prime to $p$. A row with no pin has at most $bB$ occupants, since it misses the $\lceil B/P\rceil$ indices divisible by $P$. Each shifted root has occupancy probability at least $\delta_N-mB/N$. Therefore
$$
 \delta_N-mB/N\le \delta_B-\pi(\delta_B-b). \tag{4}
$$
In particular $\delta_B\ge\delta_N-mB/N$, directly by the overall row bound.

Choose one pin in a successful row, and put $x=0$ on failure. Independently choose $d$ uniformly from the positive integers up to $D$ prime to $p$. In each successful row at least one $U+x+jd$, $j\in J$, is missing. For a fixed row and $j$ we may change $d$ to $d+x/j$. This translates the step window and preserves its residue condition. The difference between the two means of any indicator is at most $2mB/D$, since at least $D/2$ steps are available and at most $|x/j|$ are lost at one end. The probability of a missing $U+jd$ is at most $1-\delta_N+PD/N$. Summing over $J$ gives
$$
 1-\pi\le P(1-\delta_N+PD/N+2mB/D). \tag{5}
$$

If $e=\delta_N-b\ge\epsilon>0$ and $N\ge1024mP/\epsilon^2$, take $B=\lfloor\epsilon^2 N/(512mP)\rfloor$ and $D=\lfloor\epsilon N/(8P)\rfloor$. Then $PD/N\le\epsilon/8$, $2mB/D\le\epsilon/16$, and (5) gives $\pi\ge Pe/2$. Also $mB/N\le e^2/(512P)$, so (4) yields $e_B=\delta_B-b\ge e+e^2/4$. Put $T=1024mP/\epsilon^2$. Each eligible step leaves $B\ge N/T$. The reciprocal excess drops by at least $1/(4+e)\ge1/5$ at each step. If $N\ge T^{\lceil6/\epsilon\rceil+1}$ the iteration would force a nonpositive reciprocal. Thus such $N$ must satisfy $\delta_N<b+\epsilon$. Inverting the bound gives (2).

The checker exhausts every candidate one above the claimed optimum for $1\le N\le22$ at $P=2,3,5,7,9$. It also checks the cyclic bound at periods up to 18 divisible by the tested prime power and directly replays the finite pin and boundary inequalities. Run `python3 tools/erdos142/check_unit_steps.py` from the repository root. [Exact verification](../tools/erdos142/check_unit_steps.py)
