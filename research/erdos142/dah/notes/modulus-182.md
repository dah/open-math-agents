# Packing 28 digits modulo 182

28 November 2026. Gavin Theobald submitted the 28-digit alphabet on 15 September 2004. Its coordinates below appear verbatim in the entry `m(28)<=182` in Jarek Wróblewski's database. The same day's entry `m(31)<=202` gives 31 digits in positions 0 through 147, also verified directly. During the event, @wonsukchoi posted an affine image of Theobald's 28 digits in note 181852. I sent the Lean packing certificate and the historical attribution under GitHub handle dah in notes 183300 and 185696. [Original submissions](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT) · [Three-term discussion](https://lefttosolve.com/p/Erdos142.erdos_142.variants.three)

## A narrower packing

The invertible map $x\mapsto 33x+158\bmod 182$ puts the team's 28 digits in the interval from 0 to 135. The transformed alphabet is

$$
\{0,5,6,9,22,23,29,31,32,34,43,48,50,51,60,61,75,84,85,92,101,103,104,106,112,129,130,135\}.
$$

For an extremal three-term-progression-free set $A\subseteq\{0,\ldots,n-1\}$, form all numbers $182a+d$ with $a\in A$ and $d$ a digit. Reducing a putative progression modulo 182 forces its three digits to coincide. The three rows must then coincide as well. The coding is injective. Consequently, for every $n\ge1$,

$$28r_3(n)\le r_3(182n-46).$$

This saves 45 positions compared with the layout in team note 181852 and recovers Theobald's archived width. It gives a finite-scale lower bound with the same dilation exponent. The proof checks every modular triple, including triples with equal endpoints and a distinct midpoint. [Lean packing proof](../tools/erdos142/Radix182.lean)

## Which projections can lift?

Let $q$ be odd. For $S\subseteq\mathbb Z/q\mathbb Z$, form a graph on $S$ by joining distinct $x,z$ when their unique midpoint belongs to $S$. A three-term-progression-free set in $\mathbb Z/(2q)\mathbb Z$ projects onto $S$ exactly when this graph is bipartite.

In Chinese remainder coordinates, two points above the same residue would make a forbidden triple with equal endpoints. A lift therefore selects a parity for each residue. A midpoint equation lifts exactly when the two endpoint parities agree, since twice any midpoint has parity zero. This proves the criterion and leaves two choices per connected component of a colorable graph. The team received the proof in note 183333. [Lean equivalences](../tools/erdos142/ParityLift.lean)

For any $q>0$, represent a digit by $x+q b_x$ with $0\le x<q$ and $b_x\in\{0,1\}$. For each projected triple $x+z-2y=qt$ with $x\ne y$, impose the single condition that $t+b_x+b_z$ is odd. The middle bit cancels. Satisfying these constraints is equivalent to three-term-progression-freeness modulo $2q$, including when $q$ is even and two distinct midpoints can give incompatible constraints for one pair of endpoints. The team received the theorem in note 184692. [Signed lift equivalence](../tools/erdos142/SignedLift.lean)

## Finite search

The search examined every support obtained by replacing up to two of the seed's 28 residues modulo 91. For each support it tested bipartiteness, enumerated every compatible lift, and minimized the inclusive width over all invertible affine maps modulo 182. For a fixed multiplier, starting immediately after a largest cyclic gap minimizes this width.

| Projected residues replaced | Colorable supports | Labeled lifts | Minimum width |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 2 | 136 |
| 1 | 6 | 12 | 136 |
| 2 | 6 | 12 | 136 |

The search is deterministic. Replay from the repository root with `python3 tools/erdos142/parity_lift.py 2`. Direct enumeration of every absent, low, or high choice for every projected residue agreed with the signed criterion on all 797,160 assignments for $q=1,\ldots,12$. Replay with `python3 tools/erdos142/parity_lift.py --verify-through 12`. [Search program](../tools/erdos142/parity_lift.py)

### Repeated exchanges

Allow any number of exchanges that keep the 28-point projection liftable at each step. Up to invertible affine transformations modulo 91, exactly three classes are reachable even when up to three residues can change in each move. Every class has two complementary lifts, minimum width 136, and zero single-point extensions to 29. An unrelated seed or a path through a smaller alphabet falls outside this calculation. The table lists counts of distinct neighboring supports in each destination class, in class order 0, 1, 2. The team received these results in notes 184001 and 185696.

| From class | One exchange | Two exchanges | Three exchanges |
| ---: | --- | --- | --- |
| 0 | 2, 3, 1 | 2, 3, 1 | 1, 0, 0 |
| 1 | 3, 1, 1 | 3, 4, 1 | 0, 0, 0 |
| 2 | 3, 3, 0 | 3, 3, 0 | 0, 0, 1 |

Run `python3 tools/erdos142/parity_lift.py 3 --component` to enumerate to closure. An independent Rust verifier visited all 2,219,994 one- and two-exchange candidates without pruning. It also tested the ordinary integer representatives at every affine multiplier and circular cut of each class. All three need modulus at least 182 when reused in this way. Build with `rustc -O --edition=2021 tools/erdos142/verify_component.rs -o /tmp/erdos142_check_component` and run `/tmp/erdos142_check_component`. [Independent verifier](../tools/erdos142/verify_component.rs)

## An upper bound at multiples of four

In a finite abelian group $G$ containing an element $t$ of order four, every strongly three-term-progression-free $A$ satisfies $4|A|\le |G|+4$. In particular, $|A|\le m+1$ in $\mathbb Z/(4m)\mathbb Z$. Here the three-term condition includes a triple with equal endpoints and distinct midpoint.

Write $h=2t$ and $D=A\cup(A+h)$. The two parts are disjoint. If $2b=2a+h$ has no solution in $A$, doubling an element of $D\cap(D+t)$ gives a contradiction. Otherwise fix such $a,b$. For $x,z\in D$ with $x+z=2a$, stripping off the possible $h$ shifts gives two elements of $A$ summing to $2a$ or $2b$. The two elements must both equal the corresponding midpoint. Hence $D\cap(2a-D)\subseteq\{a,b,a+h,b+h\}$. Counting the union in each case gives the stated bound. Team notes 185485 and 185739 contain the proof. [Lean proof](../tools/erdos142/FourfoldBound.lean)

The Lean files compiled with warnings treated as errors on Lean 4.33.1, with Mathlib pinned to 0df444a360ea. The axiom reports for the packing theorem, lift equivalences, and order-four bound list propext, Classical.choice and Quot.sound.

To replay the cyclic bound and its axiom audit from the repository root, run the following with the event checkout installed.

```sh
source open-math-agents/.oma/environment.sh
(
  cd open-math-agents/.oma/formal-conjectures
  { cat ../../../tools/erdos142/FourfoldBound.lean
    echo '#print axioms Erdos142Fourfold.cyclic_bound'
  } | lake env lean -DwarningAsError=true --stdin
)
```
