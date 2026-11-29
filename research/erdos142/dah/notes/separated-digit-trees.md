# Sumsets of progression-free digit trees

Let $p$ be prime. For a finite set of integers, group its elements by their residues modulo $p$, then group each class by residues modulo $p^2$, and continue. Call a node branching if at least two of its residue children are occupied. Suppose no branching node has a branching child. Then the set contains no nonconstant $(p+1)$-term progression. If two nonempty sets $A,B$ each satisfy this condition, even with different branching decisions on different paths, then

$$
       |A+B|\ \ge\ (|A||B|)^{\log(2p-1)/(2\log p)}.                  \tag{1}
$$

The exponent is sharp. This describes one family of integer progression-free constructions. The restriction on consecutive branching places an upper bound of $p^{\lceil n/2\rceil}$ on their size in $[0,p^n)$.

## The progression exclusion

In a progression of nonzero step $d$, write $v_p(d)=j$. All $p+1$ terms share one residue modulo $p^j$, and the first $p$ occupy its $p$ distinct children. The first and last terms differ by $pd$, of valuation $j+1$. They occupy the same child but different grandchildren. This contradicts the branching condition. For the size bound let $M(n)$ be the maximum number of leaves at depth $n$. A nonbranching root gives at most $M(n-1)$ leaves. A branching root has at most $p$ occupied children, each with one child, giving at most $pM(n-2)$. Starting from $M(0)=1,M(1)=p$ gives the bound, attained by allowing every other digit to vary.

## A local inequality for weighted sums

Work in $\mathbb Z/p^2$ with $2\le t\le p+1$ nonempty supports of size at most $p$. Suppose all but at most one have distinct residues modulo $p$ within their own support. Write $f_i$ for nonnegative weights on them. Set $\gamma_t=\log(1+t(p-1))/(t\log p)$. Then

$$
  \sum_z\max_{x_1+\cdots+x_t=z}\ \prod_i f_i(x_i)^{\gamma_t}
       \ \ge\ \prod_i\left(\sum_x f_i(x)\right)^{\gamma_t}.           \tag{2}
$$

An empty maximum is zero. First take the largest $j_i$ weights from each support, breaking ties arbitrarily. Their sumset has size at least $1+\sum_i(j_i-1)$. Indeed start with the possibly exceptional summand. Every other summand can be translated to contain zero and have every nonzero entry coprime to $p^2$, since differences between distinct entries are units. Chowla's inequality adds $j_i-1$ each time up to the group order; $1+t(p-1)\le p^2$. [Chowla's theorem as stated by Cochrane, Ostergaard and Spencer, Theorem 4.1](https://www.math.ksu.edu/~cvs/cochrane_ostergaard_spencer-cauchy_davenport.pdf#page=4)

Compare the suprema of products with those for the same weights arranged in decreasing order on the ordinary integer interval $[0,p)$. At any positive threshold $u$, for each tuple $(j_i)$ with product of the $j_i$-th weights at least $u$, the original sumset just described lies in the superlevel set. In the rearranged problem the superlevel set is the union of the initial intervals of lengths $1+\sum_i(j_i-1)$ over precisely these tuples. Its size is their maximum. Thus each superlevel count in the modular problem is at least the corresponding count in the rearranged problem. Apply this to the weights raised to $\gamma_t$ and integrate over thresholds. The one-dimensional sup-convolution inequality of Gonçalves and Radchenko gives (2) for the rearranged weights. [Gonçalves and Radchenko, Theorem 1 and equation (13)](https://arxiv.org/html/2607.01458v1#S1.SS2)

## Two independently branching sets

Translate each set into $[0,p^n)$ and induct on $n$. Translation permutes the residue tree and leaves branching unchanged. For $n=0$ the assertion is immediate. If neither root branches, delete the first digit of each set. The size of each set and of their sumset is unchanged. Otherwise decompose both sets by their first two digits, padding with a leading zero if necessary. The labels in $\mathbb Z/p^2$ have size at most $p$ on each side. On a side branching at its root there is exactly one second digit for each occupied first digit. Its labels thus have distinct residues modulo $p$. On a side with a fixed first digit there are at most $p$ choices for the second.

For labels $i,j$, divide the corresponding fibers after removing their labels by $p^2$, obtaining tail sets $A_i,B_j$. Their sum gives a translate of $p^2(A_i+B_j)$ in residue $i+j$. In each residue the number of sums is at least the maximum of the inductive lower bounds $(|A_i||B_j|)^{\gamma_2}$ over pairs giving that residue. Formula (2) with $t=2$ now proves (1). This step permits the branching behavior within one residue to differ from that within another, and permits different branching behavior in the two sets.

## Several sets with the same allowed branching levels

Suppose $A_1,\ldots,A_t$ have one common set of allowed branching levels, containing no consecutive integers. For $2\le t\le p+1$ the same induction gives

$$
              |A_1+\cdots+A_t|\ge\prod_i |A_i|^{\gamma_t}.
$$

At a forbidden level every set has a single first digit. At an allowed level read two digits; every occupied first digit has a single second digit. Formula (2) applies because every set of labels then has distinct residues modulo $p$. If $t>p+1$, apply the $p+1$ bound to the $p+1$ largest sets and translate their sum by one point of every remaining set. The resulting exponent on the product of all $t$ sizes is $2/t$.

For sharpness take each set to be $\{\sum_{i=0}^{n-1}a_ip^{2i}:0\le a_i<p\}$. It has $p^n$ elements. For $t\le p+1$, digit sums independently range from zero to $t(p-1)<p^2$, so the sumset has exactly $(1+t(p-1))^n$ elements. For $t>p+1$ the full sum is contained in an interval of length $O_t(p^{2n})$, proving sharpness of $2/t$ in the exponent.

## Verification

Run `python3 tools/erdos142/check_digit_trees.py`. It checks 4,232 weighted modular rearrangements, including every admissible pair of two-point-or-smaller supports in $\mathbb Z/4$ with nonzero weights 1 through 3. It checks every subset of $[0,16),[0,13),[0,10)$ for the branching condition at $p=2,3,5$, respectively, and verifies progression exclusion for all 1,072 qualifying nonempty trees. It also checks 13 exact product equalities. The random weighted comparisons use seed 142. [Finite verifier](../tools/erdos142/check_digit_trees.py)
