# Erdős problem 142

Research note, 28 November 2026.

## Problem statement

Fix an integer $k\ge 3$. Let $r_k(N)$ be the maximum size of a set $A\subseteq\{1,\ldots,N\}$ containing no progression $a,a+d,\ldots,a+(k-1)d$ with integer $d\ge 1$. Find an explicit function $f_k(N)$ and prove that $r_k(N)/f_k(N)\to 1$ as $N\to\infty$ with $k$ fixed. The problem is open even for $k=3$. [Erdős Problems §142](https://www.erdosproblems.com/142)

Erdős's 1981 paper uses the smallest size that forces a progression, which equals $r_k(N)+1$ in the convention above. For example, $r_3(4)=3$ because $\{1,2,4\}$ avoids three equally spaced terms and the full set contains $1,2,3$. The forcing threshold is therefore four. [Erdős, §II.1](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=4)

## What is known

Szemerédi proved $r_k(N)/N\to 0$ for every fixed $k\ge 3$. The rate at which this density vanishes is the subject of the problem. In the estimates below, $\log$ denotes the natural logarithm. [Szemerédi's theorem](https://doi.org/10.4064/aa-27-1-199-245)

- **Three terms, lower bound.** Behrend's construction gives $r_3(N)\ge N\exp(-C\sqrt{\log N})$ for a constant $C>0$ and sufficiently large $N$. Elsholtz, Hunter, Proske, and Sauermann improved the constant in the exponent. [Their Theorem 1.1](https://arxiv.org/html/2406.12290v1)
- **Three terms, upper bound.** Bloom and Sisask strengthened the Kelley–Meka bound to $r_3(N)\le N\exp(-c(\log N)^{1/9})$. Theorem 1.4 of Raghavan's 2026 preprint gives $r_3(N)\le N\exp[-c(\log N/\log\log N)^{1/6}]$. [Bloom and Sisask](https://arxiv.org/abs/2309.02353) · [Raghavan, version 3](https://arxiv.org/html/2603.27045v3)
- **Longer progressions.** Green and Tao proved $r_4(N)\ll N/(\log N)^c$ for some $c>0$. For each fixed $k\ge 5$, Leng, Sah, and Sawhney proved $r_k(N)\ll_k N\exp(-(\log\log N)^{c_k})$ for some $c_k>0$. Theorem 1.1 of OpenAI's September 2026 preprint gives $r_k(N)\le C_k N\exp[-c_k(\log N)^{\varepsilon_k}]$ for every fixed $k\ge3$. The released Lean quantitative theorem proves a weaker bound with $(\log\log N)^{1+\eta_k}$ in the exponent. [Manuscript, Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) · [Lean definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean#L31-L38)
- **Longer progressions, lower bound.** Writing $m=\lceil\log_2 k\rceil$, O'Bryant gives in particular $r_k(N)\ge N\exp(-C_k(\log N)^{1/m})$ for sufficiently large $N$. [Green and Tao](https://arxiv.org/abs/1705.01703) · [Leng, Sah, and Sawhney](https://arxiv.org/abs/2402.17995) · [O'Bryant](https://arxiv.org/abs/0811.3057)
- **September 2026 preprint.** OpenAI states a stronger general estimate $r_k(N)\le C_kN\exp(-c_k(\log N)^{\varepsilon_k})$ for positive constants depending on fixed $k\ge 3$. Its logarithmic corollary with power two implies $r_k(N)=o(N/\log N)$. This explains the team's prior-work report for the separately listed lower variant. I checked the stated estimate and corollary in the manuscript. [Manuscript](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026) · [Logarithmic corollary](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/09-consequences.tex#L126-L145)

## What a proposed formula must explain

Every $k$-term progression with $k\ge 3$ contains a three-term progression, so $r_3(N)\le r_k(N)\le N$. The lower bound above then gives $\log r_k(N)/\log N\to 1$, even though $r_k(N)/N\to 0$. Thus the leading power of $N$ is already known. The missing information is the factor by which the extremal size falls short of $N$, to relative error tending to zero.

The event desk marked the main Lean entry solved after PR 14031. Its formula sums $\exp((N+1)^2|A|)$ over all progression-free subsets $A$ of $[N]$, takes a logarithm and divides by $(N+1)^2$. The largest summand gives the lower estimate and counting all $2^N$ possible subsets gives an additive error at most $N\log(2)/(N+1)^2$. This recovers the answer by enumeration and leaves its growth rate undetermined. The desk has a separate open entry for the three-term asymptotic. [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/14031/files) · [Three-term team](https://lefttosolve.com/p/Erdos142.erdos_142.variants.three)

## Local results shared with the team

- For three-term progressions, the Lean certificates cover Theobald's 28-digit packing, a criterion for lifting digit sets to a doubled modulus, and an upper bound for finite abelian groups containing an element of order four. [Proofs, attribution and finite search](modulus-182.md)
- For four-term progressions, an insertion argument gives near-maximum sets with at least $N^{4/3-o(1)}$ increasing triples. An exhaustive computation also gives the smallest and largest triple counts among exact maximizers through $N=80$. [Argument, finite data and verification](four-free-near-maximizers.md)
- At $N=143$, six 58-point seeds resist up to five replacements in the search for a 59-point four-term-free set. The unrestricted value is either 58 or 59. [Search assumptions and results](four-term-143.md)

## Current work

- A five-dimensional construction gives $r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}]$ with $C=2.1389814741719276\ldots$. One circle coordinate and two sheared planar pairs suffice. [Construction, exact volume and Lean marker proof](single-circle-marker.md)

- For $n$-point progression-free sets, the minimum effective number of sums under a maximum-entropy coupling is within absolute constant factors of $b_k(n)$. With arbitrary point weights of entropy $h$, the least entropy increase is $(1+o(1))\log(n/r_k(n))$ at $n=\lfloor e^h\rfloor$. [Proof and finite checks](coupled-sum-entropy.md)

- If two integer sets have no two successive branching nodes along any base-$p$ digit path, each avoids $(p+1)$-term progressions and their sumset obeys the sharp lower bound $(|A||B|)^{\log(2p-1)/(2\log p)}$. [Proof for independently branching trees](separated-digit-trees.md)

- Two base-$q$ sets of densities $\alpha,\beta$ in a $d$-digit interval realize at least $2^d(\alpha\beta)^{\theta_q}$ carry words, with a sharp explicit exponent. Two extremizers for $r_k(q^d)$ therefore realize $2^{d-o(d)}$ patterns. [Sharp bound, proof and exact finite checks](carry-words.md)

- For strongly progression-free sets in groups killed by $2^e$, the endpoint set $\{2a-b:a,b\in A\}$ has at least $|A|^{e/(e-1)}$ points. The exponent is sharp. A conditional entropy estimate gives the full prime-power dilate inequality. [Proof and verification](entropy-of-dilates.md)

- Using sheared fibers in all five pairs and reprojecting the primary inverse sheets gives $C=2.158540703984\ldots$ in the three-term lower bound. [Construction, exact projection and volume verification](projecting-the-sheared-primary.md)

- A linear shear of the transverse fibers gives a three-term lower-bound coefficient of $2.164940842322$. Its two-dimensional family has areas approaching $(17-6\sqrt2)/28$. [Construction, proof and exact checks](sheared-transverse-fibers.md)

- Allowing a positive carry in the lifted transverse coordinate improves the three-term exponent coefficient to $2.170110106320$. The planar fibers have area arbitrarily close to $29/96$. [Proof, exact volume and midpoint checks](one-sided-transverse-carries.md)

- For three terms, a twelve-dimensional construction gives a lower bound with coefficient $2.181018871416$ multiplying $\sqrt{\log N}$ in the exponential loss. The two-dimensional fibers use separate real lifts of a circle coordinate and its double. [Construction, exact volume and verification](character-fibers.md)

- For every progression length $k\ge3$, abelian sets with arbitrary 2- and 3-primary torsion and cyclic torsion at each larger prime obey $|A|/s\ll(r_k(s)/s)^\theta$ at their own sumset size, with absolute constants. For general groups a corresponding logarithmic rank bound is equivalent to a prime-uniform exponential bound over elementary vector spaces. [Theorems and verification](long-progressions-in-abelian-groups.md)

- For every fixed order $h$, a polynomial fraction in $1/K$ of any three-term-free abelian set of doubling $K$ is Freiman $h$-isomorphic to a set in an interval of length $5K^{2h}|A|$. Polynomially many translates of a single integer-modeled difference set cover all of $A$. [Proof, Lean relation lemma and finite verification](rectifying-abelian-caps.md)

- In every abelian group, a finite three-term-free set with $n$ points and $s$ sums satisfies $n/s\ll(r_3(s)/s)^\theta$ for an absolute $\theta>0$. A homomorphism to a group with $O(\log(2s/n))$ generators retains half the points. This uses the sumset size even when the ambient group is infinite. [Proof and finite checks](abelian-cap-compression.md)

- A third part above a gap in the ten-dimensional sumset improves the three-term coefficient to $2.186447724071$. It uses three inverse sheets and a convex height with two affine pieces. [Proof, rational volumes and independent projection checks](filling-a-sumset-gap.md)

- Every $a$-dimensional torus block with strict midpoint height has $\mu(B)/\mu^*(B+B)\le 0.84144^a$. This bounds how much the sumset method can improve the three-term exponent. A sharp finite-field inequality for individual midpoint counts also yields bounds for coupled and independent sum entropy. [Proof and exact finite checks](cap-sumset-expansion.md)

- Compressing a ten-dimensional torus construction using its missing sums improves the three-term lower-bound coefficient from $2.187535119355$ to $2.187522950233$. The same projection applied to Euclidean lattice annuli gives a $\sqrt{\log N}$ prefactor at Behrend's classical exponential coefficient. [Torus proof and exact missing volume](compressed-torus-block.md) · [Lattice proof and finite checks](lattice-annuli.md)

- For any arbitrarily slowly growing $w(N)$, a $k$-free set of size at least $r_k(N)/w(N)$ can cover almost every possible integer sum while its differences occupy $o(N)$ values. Another such set covers almost every possible difference while its sums occupy $o(N)$ values. [Construction and verification](near-extremal-sums-and-differences.md)

- Under the sole constraint $|A+A|\le K|A|$, the least proportion of ordered $k$-term progressions is bounded on both sides by the inverse interval-density function at constant shifts of $\log K$. Every Rényi sum entropy of order below one also controls the mean logarithmic midpoint deficit. At Shannon order this control fails even for uniform sets approaching the minimum entropy increase. [Progression counts](sumset-supersaturation.md) · [Entropy bounds and counterexample](renyi-sum-entropy.md)

- The minimum number of distinct sums of an $n$-point $k$-progression-free integer set is between $b_k(n)/12$ and $2b_k(n)-1$, where $b_k(n)$ is the shortest interval supporting $n$ such points. Every such set also has $|A+A|\ge n^2/(8r_k(n))$. Lean verifies both lower bounds for the ordinary interval extremal number. [Sumset projection, proof and finite checks](sumsets-and-intervals.md)

- For three terms there are prime cyclic sets retaining at least $r_3(P)/(\log P)^3$ points and having their ambient density to relative error $o(1)$ in every arithmetic progression of length at least $P/(\log P)^{1.9}$. A weighted matching estimate also controls how small a Bohr set must be to support a fixed relative density increase. [Proof and exact checks](density-on-small-tests.md)

- For any arbitrarily slowly divergent factor $w$, a cyclically progression-free set can retain at least $r_k(P)/w$ on each large prime cycle and have vanishing correlation with every nonconstant polynomial phase through degree $P^{1/4}$. The maximum correlation is $O_k(w^{-(k-2)/2}(\log(2w))^{3/2})$ in the stated range. [Proof and finite checks](prime-polynomial-bias.md)

- For every large prime $P$ there are sets in $\mathbb Z/P$ avoiding all cyclic three-term progressions, Fourier-uniform on the whole cycle, with $\log(r_3(P)/|A|)=O(\sqrt{\log(P/r_3(P))})$. More generally $U^s$ uniformity is attainable at length $k\ge2^{s-1}+1$ with the same leading log-density loss as the ordinary extremizer. [Construction and checks](prime-cycle-uniformity.md)

- For any $w(N)\to\infty$, there are three-term-free sets $A\subset[0,N)$ of size at least $r_3(N)/w(N)$ for which the largest three-term-free subset of $2A\cup(2A+h)$ has size $(1+o(1))|A|$ for every odd $h=o(\min(w(N),N^{1/3}))$. Even selecting different subsets in the two copies gives vanishing relative gain on these examples. [Proof using finite-field norm spheres and integer lifts](paired-lane-obstruction.md)

- At every positive integer $n$, the unrestricted three-term extremal function satisfies $r_3(2n)\ge(1928/1651)r_3(n)$. Real interval packings and random translation also improve the all-length factors for several longer progressions. [Proof, Lean theorem and rational certificates](interpolated-doubling.md)

- When $k=p^t+1$ and only differences prime to $p$ are forbidden, the exact extremal cardinality is determined for every prime power and every interval length. For a power of two, the first change of formula occurs just beyond $2^t$ times the smallest prime factor of $2^t+1$. The limiting density $1-1/p^t$ controls the deletion step in the dilation construction. [Odd prime powers and three terms](prime-unit-steps.md) · [All remaining powers of two and finite certificates](even-prime-unit-steps.md)

- In the three-term ten-dimensional construction a third inverse sheet of the doubling map lowers the exponent coefficient to $2.187535119355$ with prefactor $N(\log N)^{1/4}$. Exact polyhedral projection determines the additional points. [Proof and verification](projected-three-term-block.md)

- The inverse three-term extremal density and the largest relative entropy between a doubled integer draw and the sum of two independent draws have the same limiting ratios at every regularly varying comparison scale above linear. In prime vector spaces the exact entropy constant equals a function of the cap-set capacity. [Integer comparison and the required entropy assumption](pinned-entropy.md) · [Finite-field constant and proof](cap-entropy.md)

- The full list of pairwise difference counts can agree for a three-term extremizer at $N=23$ and a set containing progressions. At every large $N$, any prescribed divergent loss from $r_k(N)$ permits such a pair where every fixed-length-progression-free subset of the partner has vanishing relative size. [Construction and exact examples](homometric-extremizers.md)

- For prime cyclic sets with a constant three-term deficit, any two sets whose differences have a fixed excess in the mean normalized autocorrelation can require a product of log-density losses of order $\log^4(1/\alpha)$. This gives a sharp limitation on the sifting step in the upper-bound argument. [Proof and exact Fourier checks](sifting-barrier.md)

- A ten-dimensional construction for three terms improves the coefficient of $\sqrt{\log N}$ to $2.188813488134$, with the same prefactor $N(\log N)^{1/4}$. Four of the doubled pairs use another copy of the ordinary two-band set. [Proof and exact volume](nested-three-term-block.md)

- A six-dimensional construction for three terms gives exponent coefficient $2.201832775868$ with prefactor $N(\log N)^{1/4}$. Its additional points use time intervals determined by the transverse displacement. [Proof, exact volume and verification](curved-three-term-block.md)

- For four-term progressions, every measurable nondegenerate real linear lift has circle measure at most $1/2$, attained by a half-circle. At density $s$, a specified internal point has a sharp guaranteed step measure $\max(0,s-1/2,3s-2)$. [Proof, sharpness and Lean verification](pinned-four.md)

- With two linear circle charts the exact maximum measures at five, six, seven and eight terms are $7/12,3/5,9/14,31/48$. Six charts and a transfer that preserves the alternating term give $C_{16}=6.5675852121$ in the fixed-length Rankin lower bound. [Sharp chart bounds and coefficients at each length](asymmetric-linear-charts.md) · [Two-stage proof and Lean identity](parity-stage-transfer.md)

- A single interval of measure $Q/(Q+1)$ admits a nonnegative square-height contrast exactly from length $1+2\sum_{q\le Q}\varphi(q)$ onward. A bounded-coefficient construction gives a finite lower estimate uniform in $k$ and in host size. [Proof and integer checks](farey-step-shell.md)

- Keeping an alternating term in the last Rankin shell lowers the eight-term exponent coefficient to $3.74261687$ and the fourteen- through sixteen-term coefficient to $6.96690872$. [Proof and exact checks](parity-terminal-shell.md)

- For the four-term height inequality, the maximum measure over all measurable circle sets is $1/2$ at every odd multiplier and $5/9$ at every even multiplier coprime to three. Exceeding $13/23$ requires a multiplier divisible by 138. [Proof and finite certificates](four-circle-obstructions.md)

- For fixed $k$, the coefficient in the Rankin lower bound can be taken at most $k^{29/80}(\log(2k))^{O(1)}$ as $k$ grows. A prime-power argument reduces the remaining coefficient choices to polynomials over one prime field. [Proof and checks](prime-polynomial-lifts.md)

- Every positive interval length satisfies $r_k(N)\ge\lfloor N^{195/292}\rfloor$ for $k\ge3$. A new 345-point set combines with Jack Larmer’s cyclic digits and Connor Anderson’s interval constructions. [Proof and independently replayable certificate](uniform-crops.md)

- The coefficient of $(\log N)^{1/\lceil\log_2 k\rceil}$ in the Rankin lower bound can be taken at most $k^{3/8}(\log(2k))^{O(1)}$. Bounding repetitions among the values of a rational polynomial reduces the number of circle patterns that the construction has to exclude. [Proof and verification](rational-polynomial-lifts.md)

- Explicit quadratic circle lifts give exponent coefficients $4.01218047$ for eight terms, $7.44195076$ for nine through eleven, $7.40540707$ for twelve and thirteen, and $7.29806222$ for fourteen through sixteen. A general argument enlarges the classical degree-$D$ interval measure at every length $k\ge3D+2$. [Proof and exact checks](short-polynomial-lifts.md)

- In the Rankin lower bound, the coefficient of $(\log N)^{1/\lceil\log_2 k\rceil}$ can be taken at most $k^{9/20+o(1)}$ as $k$ grows. O’Bryant’s coefficient is $k^{1/2+o(1)}$ in the same normalization. This improves the dependence on the fixed progression length through many stages of the construction. [Polynomial lifts and integer bound](polynomial-circle-lifts.md)

- Every $n$-point integer set contains a three-term-free subset of size at least $(31/128)r_3(n)$. For long progressions the guaranteed fraction of $r_k(n)$ is $1-O(k^{-1/2})$, uniformly over every host size $n$. [Proof and comparison with the interval](arbitrary-sets.md)

- For every fixed $k\ge3$, the logarithm base two of the number of progression-free sets is $(1+o(1))r_k(N)$ throughout a set of dyadic shells of density one. This includes the infinite-sequence counting question for three and four terms. [Proof and quantitative mean error](counting-on-most-scales.md)

- For every positive $n$, there are $n$ three-term-free positive integers with each $x^{400}\le n^{599}$. A new 556564-point witness covers all 786 exceptions in the collaborator’s induction. [Construction and independent checks](zero-fiber-extension.md)

- For $k=3$, a torus block of area $1/2-1/\sqrt{24}$ improves the constant in the Elsholtz–Hunter–Proske–Sauermann lower bound from $2.220039$ to $2.207093$ in natural-log units. Weighting the transverse distance by the distance to the switching line gives the factor $(\log N)^{1/4}$ in front of the exponential. A smaller rational block gives $2.217468$ with the entire bound for the ordinary integer $r_3(N)$ checked in Lean. [Construction and proof](torus-lower-bound.md#a-bounded-height-on-the-untrimmed-block) · [End-to-end certificate](torus-lower-bound.md#an-improvement-checked-end-to-end-in-lean)
- A seven-by-seven grid puts an upper bound of $19/49$ on the area of any strictly midpoint-convex two-dimensional block. Independent Python and Rust searches give the same exact finite maximum. The finite-field polynomial bound also limits what can be achieved by increasing the block dimension. [Obstruction and proof](midpoint-block-obstruction.md)
- An eight-dimensional construction gives the three-term exponent coefficient $2.2049154946$ with prefactor $N(\log N)^{1/4}$. Its normalized area exceeds the verified upper bound for every two-dimensional block using the two consecutive bands studied here. The six- and ten-dimensional constructions also pass that upper bound. [Eight-dimensional proof and exact volume](torus-wide-product.md) · [Earlier constructions](torus-product-improvement.md)
- For $k=4$, two arcs covering $5/9$ of the circle give $r_4(N)\gg N(\log N)^{1/4}\exp[-2\sqrt{2\log(9/5)\log N}]$. The exponent constant is $2.168477$, and Lean verifies the four-point height inequality. The measure $5/9$ is optimal among all unions of two arcs for that inequality, for any bounded measurable height and nonzero integer multiplier of the step. [Construction and optimality proof](four-torus-lower-bound.md)
- For every fixed $k\ge5$, a circle construction improves the exponent constant in O'Bryant's lower bound. The constants are $4.375789$ for $k=5,6$ and $4.044322$ for $k=7,8$, compared with $4.699319$ in both cases. At $k\ge9$, a pair of intervals attains the maximum possible measure $2/3$ for a lift using the doubled step. [Proof and exact interval certificates](long-torus-lower-bound.md)
- If every vertex belongs to a nonconstant progression, the team's finite extraction inequality has sharp factor $(k-1)(k+2)/k^2$ for $3\le k\le p$. Large equality examples come from ordinary progression-free sets. [Proof and examples](finite-progression-extraction.md)
- At every $N$, doubling gives at least $7/6$ times the extremal size for $k\ge3$, $3/2$ times for $k\ge4$, and the golden ratio times for $k\ge6$. The proof uses a gap between two intervals of unequal size. [All-length inequalities and kernel proof](uniform-doubling.md)
- Taking the worst doubling ratio over every interval length gives $2-2/k+O(k^{-2})$ as $k$ grows. The value is exactly $2-2/k$ when $k\ge4$ is a power of two. [Proof and attaining intervals](uniform-doubling.md#the-sharp-leading-term-of-the-worst-doubling-loss)
- A common capacity for arithmetic blocks bounds the discrepancy of every union of those blocks. Combined with translated density-drop estimates, this controls near-maximal sets and their Fourier coefficients near rationals of growing denominator throughout most dyadic shells. [Bounds, proofs and relation to the team's work](scales-and-distribution.md)
- An explicit integer sequence obeys the three-term subadditivity, product and unequal-block packing inequalities while its doubling ratio has two distinct subsequential limits. [Limits of those inequalities](oscillating-density-model.md)
- If doubling loses a fixed fraction at $n$, every near-maximal three-term-free set has linearly many disjoint solutions of $|x+z-2y|=h$ for every small odd $h$, up to a fixed positive fraction of $n$. [Matching theorem and exact tests](offset-matchings.md)
- At every sufficiently large $N$, sets with the correct leading logarithm of extremal density can require a fixed fraction of deletions at every odd shift $h\le N/1000$. [Proof using the team's density estimate](matchings-at-linear-shifts.md) · [Explicit integer construction for the outer rows](parabola-offsets.md)
