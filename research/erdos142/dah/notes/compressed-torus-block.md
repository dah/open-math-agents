# A smaller three-term exponent from missing sums

For $r_3(N)$ on the ordinary integer interval, with natural logarithms,

$$
 r_3(N)\gg N(\log N)^{1/4}\exp[-C\sqrt{\log N}],
 \qquad 2.18752295023295<C<2.18752295023298.                         \tag{1}
$$

The same ten-dimensional torus set previously gave $2.18753511935508\ldots$. The improvement uses a region its sums cannot reach. This gives room to sample a longer sequence of integers and compress it back to length $N$. The gap between the upper and lower bounds for an asymptotic equivalent remains open. [Original block and exact volume](projected-three-term-block.md) · [Torus construction of Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/html/2406.12290v1)

## A projection using the measure of the sumset

Let $B\subset\mathbb T^a$ have measure $s>0$ and let $B+B$ lie in a measurable set of measure $b\in(s,1]$. Assume that $B$ has the bounded height and integrable logarithmic weights of the weighted shell construction. In particular the following two consequences suffice. For each positive integer $t$ and $0<\delta<1$, there is a shell in $B^t$ of measure at least $c s^t\delta^2/\sqrt t$. All its modular midpoint triples have a fixed nonzero integer multiple of their endpoint difference in an exceptional set of measure at most $(C_0\delta/\sqrt t)^{at}$. The constants depend only on $B$. [Proof of both estimates from the height assumptions](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

Put $M=\lceil N/b^t\rceil$ and $\delta=c_0\sqrt t\,M^{-1/(at)}$, choosing $c_0$ sufficiently small and considering $t$ for which $\delta<1$. A uniform torus direction has each of its nonzero integer multiples uniform. A union bound gives a direction $\theta$ avoiding the exceptional set at the prescribed multiple of every possible nonzero endpoint difference of indices in $[0,M)$. After this choice, let $w$ be a uniform translate, and let $X_w$ be the indices of $w+j\theta$ lying in the shell. Then every $X_w$ is three-term-free, and

$$
 \mathbb E|X_w|\gg M\sqrt t\,s^t M^{-2/(at)},\qquad
 \mathbb E|X_w+X_w|\le(2M-1)b^t\le2N+2.
$$

For the second inequality, the sum of indices is an integer $0\le j<2M-1$, and $2w+j\theta$ must belong to the product of the $t$ sumset covers. The translate $2w$ is uniform. The averaging inequality for sumset projection therefore gives

$$
 r_3(N)\gg_B N\sqrt t\,(s/b)^t N^{-2/(at)}.
$$

Choose $t$ nearest $\sqrt{2\log N/(a\log(b/s))}$, which makes $\delta\to0$. This yields the logarithmic prefactor in (1) and the coefficient $2\sqrt{(2/a)\log(b/s)}$. [Averaging inequality and Lean verification of its integer input](lattice-annuli.md#an-averaging-inequality-for-sets-with-few-sums)

## Which sums are missing

Use $B=P\cup Q$ of the ten-dimensional construction, with five coordinate pairs, $v=5/4$, $l=1/3$, $c=(21/20,1,1,1,1)$ and $R=141/50$. Its measure $s$ is the rational volume in the original proof. We can take interiors of the finitely many pieces there, preserving the measure and the height estimates. Represent an output pair as $(2l-h,1/4+d)$ modulo one with $0<h<1$ and $|d|<1/2$. Impose in all five pairs

$$
             2|d_i|<v h_i,\qquad c\mathbin{\cdot} h<R .
$$

Here the last inequality is a single constraint on the five times. Two points of $P$ cannot give this output. In each pair the sum of the endpoint time deficits must equal $h_i$. Each ordinary point has weighted deficit sum strictly larger than $R/2$. [Endpoint identity and proof](nested-three-term-block.md#two-bands-and-a-restriction-on-ordinary-endpoint-sums)

In the first pair, the ordinary projection is contained in three closed polygons, and the added projection is contained in nine closed polygons across three inverse sheets. Remove from the indicated output window all period translates of an ordinary polygon plus an added polygon, and of any two added polygons. The five remaining polygon interiors have total area

$$
                 \frac{1521875160500009}{288000000000000000}.
$$

Restrict the first output pair to this gap. It now excludes $P+Q$ and $Q+Q$ in the first pair alone. Together with the five-pair deficit test, this excludes every representation in $B+B$.

Let $g(h)$ be the transverse width of the first-pair gap at time $h$ and $f(h)=\min(1,vh)$ for $0<h<1$. The excluded ten-dimensional volume is

$$
 e=\int_{c\cdot h<R}g(h_1)\prod_{i=2}^5 f(h_i)\,dh
   =0.0000665485554546\ldots .
$$

Thus $b=1-e$ is an admissible cover measure. We have $(s/b)^{1/5}=0.3023064126816578\ldots$ and the exact coefficient in (1) is $2\sqrt{\log(b/s)/5}$.

## Verification

Run `python3 tools/erdos142/check_compressed_marker.py`. Using rational arithmetic, the program constructs each sum polygon as the convex hull of its vertex sums and subtracts all 125 relevant period translates. For each retained cell it independently checks a separating line against each pair of original summands. The minimum and maximum projection on each summand give the projection of its sum without constructing that sum polygon. Finally, integrating the affine widths using truncated-power convolutions and independently by summing over box faces gives the same rational value of $e$. The program prints both exact volumes. [Rational certificate](../tools/erdos142/check_compressed_marker.py) · [First-sheet polygons and independent midpoint checks](../tools/erdos142/check_projected_marker.py)
