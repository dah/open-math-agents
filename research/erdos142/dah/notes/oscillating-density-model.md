# What interval packing can determine about the doubling ratio

28 November 2026. To test whether the three-term size inequalities force $r_3(2n)/r_3(n)\to2$, I constructed an integer sequence $H$ satisfying the same partition, half-radix product and unequal-block packing inequalities. Its doubling ratio has subsequential limits $2$ and $31/16$. This gives a specific obstruction to deriving regular variation from those inequalities, even if the leading term of the logarithmic density loss were available.

## Construction

Put $H(0)=0$. For real $x>0$ set

$$
 w(x)=(15/16)^{\left\lfloor\sqrt{\max(\log_2 x-4,0)}\right\rfloor},
 \qquad G(x)=\int_0^x w(t)\,dt,\qquad H(n)=\lceil G(n)\rceil .
$$

The weight is positive, bounded by one, and nonincreasing. Consequently $H$ is nondecreasing, increases by at most one per step, and satisfies $H(a+b)\le H(a)+H(b)$. Also $H(n)=n$ for $0\le n\le32$. The construction is an auxiliary sequence. For example, the actual value $r_3(3)$ is two.

Halving the argument reduces the exponent of $15/16$ by at most one, so $w(x/2)\le(16/15)w(x)$. Integrating on $[x/2^{j+1},x/2^j]$ and summing the geometric series with ratio $8/15$ gives

$$
 xw(x)\le G(x)\le (8/7)xw(x).
$$

Thus $xG'(x)/G(x)\ge7/8$ wherever the derivative exists. Integration gives $G(tx)\ge t^{7/8}G(x)$ for all $t\ge1$.

## Exact integer inequalities

**Unequal blocks.** For all $a\ge b\ge1$ we have $H(2a+b-1)\ge H(a)+H(b)$. In fact, with $\alpha=7/8$ and $s=b/a$,

$$
 \frac{G(2a+b)}{G(a)+G(b)}\ge\frac{(2+s)^\alpha}{1+s^\alpha}
 \ge \frac{3^\alpha}{2}\ge \frac54.
$$

The middle expression is decreasing on $0<s\le1$, by differentiating, and the last inequality follows from $3^7\ge(5/2)^8$. For $a\ge11$ the sum $G(a)+G(b)$ is at least 12. The surplus is at least three, which pays for reducing the argument by one and rounding up both summands. For $a\le10$ all arguments are at most 29, where $H$ equals the identity. For $k=3$, this also implies every two-block gap inequality with two nonempty blocks. The allowed slot counts must both be one and the gap is at least $\max(a,b)-1$. [The inequality for genuine progression-free sets](uniform-doubling.md)

**Half-radix product.** For all integers $a,b\ge1$,

$$
 H(2ab)\ge H(a)H(b).
$$

Writing $L(x)=\max(\log_2x-4,0)$, we have $L(2ab)\le5+L(a)+L(b)$. Since $\sqrt5+2<5$, taking square roots and integer parts gives $\lfloor\sqrt{L(2ab)}\rfloor\le4+\lfloor\sqrt{L(a)}\rfloor+\lfloor\sqrt{L(b)}\rfloor$. Hence

$$
 G(2ab)\ge 2(15/16)^4(7/8)^2\,G(a)G(b).
$$

At every positive integer $n$, $H(n)\le(33/32)G(n)$, since $G(n)$ equals $n$ up to 32 and is at least 32 thereafter. The coefficient on the right above is $2480625/2097152>(33/32)^2$, which gives the claimed integer product.

## Two distinct subsequential limits

The bounds on $G$ imply

$$
 \log\frac{n}{H(n)}=\log(16/15)\sqrt{\log_2 n}+O(1).
$$

Let $X_j=2^{4+j^2}$, so the weight drops from $(15/16)^{j-1}$ to $(15/16)^j$ at $X_j$. The preceding constant interval occupies a fraction tending to one of $[0,X_j]$. The contribution before that interval is at most $X_{j-1}=o(X_j(15/16)^{j-1})$. It follows that $G(X_j)\sim X_j(15/16)^{j-1}$. The weight is constant from $X_j$ to $2X_j$, giving $H(2X_j)/H(X_j)\to1+15/16$.

Taking $Y_j=2^jX_j$ samples the middle of the constant interval $[X_j,X_{j+1})$. Here $2Y_j<X_{j+1}$ for $j\ge1$, and $G(Y_j)=Y_j(15/16)^j+O(X_j(15/16)^j)$. Therefore $H(2Y_j)/H(Y_j)\to2$.

The calculation pinpoints information that a proof for $r_3$ would need beyond these scalar inequalities. In particular, they give no control on the bounded additive term in $\log(n/H(n))$ strong enough to force the doubling ratio to converge. All assertions here are written proofs about the auxiliary sequence.
