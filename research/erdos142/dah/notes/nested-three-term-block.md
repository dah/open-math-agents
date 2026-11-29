# A ten-dimensional lower bound for three-term progressions

Let $r_3(N)$ count the largest size of a three-term-progression-free subset of $[N]$, and take natural logarithms. We obtain
$$
 r_3(N)\gg N(\log N)^{1/4}
 \exp\!\left[-2\sqrt{\log(1/A)\log N}\right],
 \qquad 0.30187987022373<A<0.30187987022375 .
$$
The coefficient of $\sqrt{\log N}$ is $2.188813488134\ldots$. The construction places four more copies of a two-band torus set inside the doubled coordinates of the added set. This improves the previous coefficient $2.201832775868\ldots$. The asymptotic equivalent for $r_3(N)$ is open. [Previous construction](curved-three-term-block.md) · [Elsholtz, Hunter, Proske and Sauermann, Theorem 1.1](https://arxiv.org/html/2406.12290v1)

## Two bands and a restriction on ordinary endpoint sums

Write $U_l$ for the following subset of the two-dimensional unit torus with coordinates $(t,a)$. Fix $v=5/4$. At times $0\le t<1/2$, take the open interval centered at $3/8$ of width $\min(1/2,1/2+v(t-l))$. At times $1/2\le t<1/2+l$, use two open intervals centered at $1/8$ and $5/8$, each of radius
$$
 \min\big(1/8,\ v(t-l)/2,\ v(1/2+l-t)/2\big).
$$
Use $l=1/3$ for the ordinary set and $k=17/50$ for the inner set $U_k$. For either choice the old bounded height $F=8t^2+(t-1/2)^2u^2\in[0,9]$, where $u$ is displacement from the arc center, gives the weighted midpoint inequality with weights $1$ and $|t-1/2|$. Indeed the proof excluding upward wraps uses just the affine width $L(t)=1/2+v(t-l)$ and the two bounds $2L(t)-1$ and $1+v-2L(t)$ for the total high width. The rest of the proof only uses the band switch and the bounds on displacement. Both sets meet these hypotheses. [Ordinary height proof](torus-lower-bound.md#a-bounded-height-on-the-untrimmed-block)

Represent a target sum by $(2l-h,1/4+d)$ modulo one, with $0\le h<1$ and $-1/2\le d<1/2$. For $x\in U_l$ define the time deficit $s_x=1/2+l-t_x$. If two points $x,z\in U_l$ sum to the target and $2|d|\le vh$, then
$$
 s_x+s_z=h. \tag{1}
$$
Their deficit sum lies in $(0,1+2l]$ and is congruent to $h$ modulo one. The only other possible value is $1+h$, in which case $t_x+t_z=2l-h<1$. Thus at most one endpoint is high. If both are low, the distance from their center sum to $1/4$ is $1/2$. Their allowed radii sum to at most $1/2-vh/2$. The target would require $1/2\le |u_x|+|u_z|+|d|<1/2-vh/2+|d|$, a contradiction. With one high endpoint the center distance is $1/4$ and the sum of the allowed radii is at most $1/4-vh/2$, giving the same contradiction.

## Ordinary points and added points

Work with five torus pairs. Put $c=(9/8,1,1,1,1)$, $R=57/20$, $\gamma=1/(2v)$, $b=\gamma-k=3/50$ and $\eta=10^{-8}$. Keep the ordinary part $P=\{x\in U_l^5:c\cdot s(x)>R/2\}$. For the added part $Q$ write the double of every pair as $(2l-h_i,1/4+d_i)$ with the representatives just specified. Require $c\cdot h\le R$.

In the first pair put $p=h/2+d/v$ and $q=h/2-d/v$. Require
$$
 2|d|<\min(1/2,vh),\quad h<1/2+2|d|/v,\quad q\ge\eta .
$$
For $h\ge1/2+l$ also require $d<0$ and $h<1/2+l+\gamma/2$. Take the first time equal to $l-h/2$ modulo one and the ordinate $1/8+d/2$ modulo one. Allow the other ordinate $5/8+d/2$ when $q\ge\gamma+p/2+\eta$. For $h\le2l$ the selected ordinates are outside the ordinary low interval by $2|d|<vh$. For $h>2l$ the selected time exceeds $1/2+l$. Thus $Q\cap U_l^5=\varnothing$.

In each of the other four pairs take every inverse sheet for which
$$
 \Xi=(h-b,\ d+3/8)\pmod1\in U_k .
$$
In ordinary coordinates $h=t'+b$ and $d=a'-3/8$ for $(t',a')\in U_k$. Indeed the shifted time range is $[b,1/2+k+b)\subset[0,1)$ and all possible $a'-3/8$ already lie in $[-1/2,1/2)$. In a low inner fiber we have $2|d|<1/2+v(t'-k)=vh$. In a high inner fiber its center has $|a'-3/8|=1/4$ and its radius is at most $v(t'-k)/2$, giving the same inequality. Equation (1) holds in all five pairs. If two ordinary endpoints have a $Q$ midpoint, their deficit vectors sum to $h$, so at least one was deleted. This rules out any $P,Q,P$ midpoint triple.

## Mixed triples with a midpoint and one endpoint in the added set

Let $y,z\in Q$ and $x=2y-z\in P$. In the first pair the time of $x$ is congruent to $T=l-h_y+h_z/2$. Its ordinate is congruent to $B+e$, with $e=d_y-d_z/2$ and $B=1/8$ or $5/8$ according to the sheet of $z$. We have $-1<T<1$ and $|e|<3/8$.

For $-1/2\le T<0$, the actual time would be $1+T\ge1/2$. The displacement from the ordinary high center must equal $e$, since it differs from $e$ by a multiple of $1/2$ and has absolute value less than $1/8$. The falling edge would force $2|e|/v<h_y-h_z/2-1/2$. The triangle inequality and $2|d_z|/v<h_z$ would imply $2|d_y|/v<h_y-1/2$, contrary to the curved first-pair condition.

For $T<-1/2$ we have $h_y>1/2+l+h_z/2$. The extra first-pair conditions at $y$ give $h_z<\gamma$ and $d_y/v<-(h_y-1/2)/2$. Since $q_z<h_z$, the upper sheet is unavailable. Also $e/v<-(h_y-1/2)/2+h_z/4<-l/2$. Then $1/8+e$ is either below the low interval or wraps above $3/4$. This excludes an ordinary low point too.

Consequently the time is $T$. At a high $x$ its rising edge gives $2|e|/v<h_z/2-h_y$, hence both $p_z>2p_y$ and $q_z>2q_y$. At a low $x$ the affine lower edge gives $q_z>2q_y$ for the lower sheet of $z$, while the affine upper edge gives $p_z>2p_y$ for its upper sheet. The possible negative representative on the lower sheet wraps above $3/4$. Since $q_y<p_y+\gamma$, the upper sheet condition and $q_y\ge\eta$ give in all cases
$$
 q_z>q_y+\eta .
$$

## Height and volume

On $P$ use the sum of the five ordinary heights, with the corresponding weights. On $Q$ use
$$
 G=1000\exp(2q_1/\eta)+64h_1+h_1^2+d_1^2+
       \sum_{i=2}^5 F(\Xi_i).
$$
Give the first pair weights one and the secondary pairs the inner weights. All these heights are bounded and the negative logarithms of the weights are integrable. In the secondary pairs this follows by Haar invariance of the doubled affine map and integrability of $-\log|t'-1/2|$.

For a midpoint triple in $Q$, the first displacements $d$ lift ordinarily since their range has width $1/2$. The integer $h_x+h_z-2h_y$ is strictly greater than $2(|d_x|+|d_z|-2|d_y|)/v-1\ge-1$. Thus the first time carry is nonnegative, as is the surplus in $q_1$ and hence in the exponential. A positive carry contributes at least 64 from the linear term. The two squares cost less than 4 in this case. At zero carry their surplus is exactly $[(h_x-h_z)^2+(d_x-d_z)^2]/2$. Each secondary triple maps by $\Xi$ to an ordinary modular midpoint in $U_k$, so its nonnegative height surplus controls its weighted doubled endpoint distance. If $y\in Q$ and just one endpoint is there, its exponential surplus exceeds $1000(e^2-2)$, and the rest costs at most $2(64+2+36)$. If $y\in P$ and an endpoint is in $Q$, the surplus exceeds $1000-90$. The all-ordinary case follows from the original weighted height and $\|2t\|\le2\|t\|$. Altogether,
$$
 \sum_{j=1}^{10} w_j(x)^2\|2(z_j-x_j)\|^2\le
 32\,[G(x)+G(z)-2G(y)] .
$$
The product-shell projection now gives the stated integer bound with $A=\mu(P\cup Q)^{1/5}$. [Projection to the integer interval](torus-product-improvement.md#height-and-projection-to-the-integer-interval)

For the deletion integrate the five ordinary fiber widths at deficits $s$ on $c\cdot s\le R/2$. For the insertion use the two allowable first-sheet widths at each $h_1$ and four inner fiber widths at $t'_i=h_i-b$ on $c\cdot h\le R$. Divide the insertion integral by four for the specified inverse sheets of the first pair. Adding to the ordinary product area $(1/2-v/12-1/(8v))^5$ and subtracting the deletion gives
$$
 \mu(P\cup Q)=
 \frac{664505687127121636271166668013711987146734487840429945462114710266057424106869059761768406931781}
 {265050073551924205977600000000000000000000000000000000000000000000000000000000000000000000000000000}.
$$

Run `python3 tools/erdos142/check_nested_marker.py` for two exact evaluations, by truncated-power convolution and by integration on boxes with integer arithmetic. The same command checks the endpoint and mixed-triple rules on grids of denominators 24, 48, 72 and 96. The parameters were selected numerically and then fixed at the rational values above. In the pinned formal-conjectures checkout, `lake env lean -DwarningAsError=true /path/to/NestedMarker.lean` checks five algebraic lemmas used in the proof. The full ten-dimensional construction and transfer are proved above in writing. [Verification script](../tools/erdos142/check_nested_marker.py) · [Lean declarations](../tools/erdos142/NestedMarker.lean)
