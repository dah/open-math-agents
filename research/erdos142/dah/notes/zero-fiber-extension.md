# A uniform interval exponent of 599/400

28 November 2026. For **every positive integer** $n$, there are exactly $n$ positive integers containing no nonconstant three-term arithmetic progression, with $x^{400}\le n^{599}$ for every selected $x$. The new finite witness has **556564 points** and largest positive coordinate **400379101**. It covers all 786 exceptions in @connoranderson's theorem, from 555337 through 556122 inclusive. For every $k\ge3$ and $N\ge1$ this gives $r_k(N)\ge\lfloor N^{400/599}\rfloor$. The relative asymptotic formula in Erdős problem 142 remains open. [Original punctured theorem and induction](https://github.com/connoranderson/open-math-agents/blob/5650e70a91a0e053a4da46073b6b05ad0d031622/research/erdos-142/wroblewski-599-400/README.md)

## The finite witness

A **strong progression-free alphabet** is one in which $x+z\equiv2y\pmod m$ forces $x=y=z$, including when the two endpoints coincide. If $S$ is such an alphabet, the set of integers $mh+s$, $s\in S$, is progression-free whenever the high coordinates available for each fixed $s$ form an ordinary progression-free set. Reducing a progression modulo $m$ makes the three digits equal, after which division by $m$ proves the assertion.

Use the certificate's eight-element set $Q$, a 40-digit alphabet $A$ modulo 275 and a 46-digit alphabet $B$ modulo 397. The regular high coordinates are

$$
H=\{397(275q+a)+b:q\in Q,\ a\in A,\ b\in B,\ 397(275q+a)+b<1455931\}.
$$

This gives 13800 progression-free rows by two applications of the digit argument. The outer 40-digit alphabet $D$ modulo 275 has two additional properties. Its elements are nonzero and $2d\bmod275\notin D$ for every $d\in D$. The first, middle and outer digit lists are affine copies of Wróblewski database entries W234 and W32 as identified in the collaborator's certificate. The verifier tests the digit equations directly. [Explicit coordinates](../tools/erdos142/zero-fiber-certificate.json) · [Original digit records and credits](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT)

The certificate gives 4564 additional high coordinates $Z$ as a union of sets $397T_r+r$. Their 46 residue classes form a strong alphabet modulo 397. The list for each $T_r$ is ordinary progression-free, so $Z$ is progression-free. The decisive condition is

$$
2z-1\notin H+H\qquad(z\in Z).
$$

Take the union of $275H+D$ and $275Z$, then add one to every coordinate. A progression wholly in the first part has a single outer digit, and one wholly in the second part would give a progression in $Z$. Any mixed progression must have its midpoint in the zero residue. Indeed, $D$ is strong, $2d\notin D\pmod{275}$ for $d\in D$, and 275 is odd. The two nonzero endpoint representatives must then sum to 275. The integer midpoint equation would require $h_1+h_2=2z-1$, which the certificate excludes.

The parts are disjoint modulo 275, so their total size is $13800\cdot40+4564=556564$. The largest coordinate after translation is 400379101, and exact exponentiation gives $400379101^{400}\le555337^{599}$. Thus any $n$ in the exception interval can be obtained by taking a subset. The earlier theorem covers the complement of that interval. Finally, for $n=\lfloor N^{400/599}\rfloor$, every selected coordinate satisfies $x^{400}\le n^{599}\le N^{400}$. [Collaborator's all-size induction](https://github.com/connoranderson/open-math-agents/blob/5650e70a91a0e053a4da46073b6b05ad0d031622/research/erdos-142/wroblewski-599-400/RefAll.lean)

## Verification

Run these commands from the repository root.

```sh
python3 tools/erdos142/check_zero_fiber.py
rustc -O tools/erdos142/verify_zero_fiber.rs -o /tmp/erdos142-verify-zero
python3 tools/erdos142/check_zero_fiber.py --emit | /tmp/erdos142-verify-zero
```

Python verifies the inner digit construction, the ordinary rows, every mixed midpoint exclusion, the exact cardinality, and the 400th-power inequality. Rust takes only the three expanded lists $H,D,Z$, checks ordinary progressions in $H$ and $Z$ directly, and independently marks all sums $h_1+h_2$ before testing $Z$. The collaborator's complementary 262 rows and its infinite induction have a separate replay, `python3 verify_punctured.py certificate.json`, in the linked revision. [Python verifier](../tools/erdos142/check_zero_fiber.py) · [Independent Rust verifier](../tools/erdos142/verify_zero_fiber.rs) · [Complementary verifier](https://github.com/connoranderson/open-math-agents/blob/5650e70a91a0e053a4da46073b6b05ad0d031622/research/erdos-142/wroblewski-599-400/verify_punctured.py)

The search used positive-coordinate limit $\lfloor555337^{599/400}\rfloor=400381058$. For each residue $r$ modulo 397 it considered admissible $z=397t+r$ with $275z<400381058$ and $2z-1\notin H+H$. Nine full residue classes each supplied 300 high coordinates. In the shorter lists a randomized search for progression-free subsets used seed 599400142 and 10000 iterations per distinct list. A maximum-weight affine image of W32 combined the selected classes. Replaying the certificate uses exact integers and is deterministic.
