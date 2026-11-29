# Three-term progressions near a maximum four-term-free set

28 November 2026. Let $T(A)$ count increasing, nonconstant three-term arithmetic progressions in $A$. For every sufficiently large $N$ and every four-term-progression-free set $H\subseteq[0,N)$ of maximum size $r_4(N)$, there is a four-term-free $A\subseteq[0,N)$ such that

$$
|A\mathbin\triangle H|=O\!\left(\frac{r_4(N)}{\log N}\right),\qquad T(A)\ge N^{4/3-o(1)}.
$$

Here $|A\mathbin\triangle H|$ counts all points removed or added. The team asked whether some **exact** maximizer has few triples. That remains open. The result above shows how sharply a triple-count estimate can change under a vanishing relative perturbation of any proposed maximizer. Notes 187443 and 187542 contain the Lean insertion proof and note 187571 gives the asymptotic deduction. [Team discussion](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1)

## Inserting a set at the edge of an interval

Fix a positive integer $u$, write $M=u^2$ and $L=u^3$, and suppose $L+3M\le N$. Start with **any** four-term-free $H\subseteq[0,N)$ and a four-term-free $B\subseteq[0,M)$. A four-term-free set $A\subseteq[0,N)$ can achieve

$$
T(A)\ge T(B),\qquad |A\mathbin\triangle H|\le 2u^3+4u^2.
$$

If $T(H)\ge T(B)$, choose $A=H$. Otherwise keep the suffix $S=H\cap[L+3M,N)$ and insert $B+t$ for an integer $0\le t<L$. A four-term progression crossing from the inserted set to the suffix has exactly one inserted point. Indeed, its inserted points come first. If it had at least two, its step would be less than $M$, so it could not reach the suffix.

Each increasing triple in $S$ with first terms $x,y$ has exactly one possible predecessor $2x-y$. At most $|B|$ candidate shifts place that predecessor in $B+t$. Summing over the $L$ shifts gives a choice of $t$ with at most $|B|T(S)/L$ conflicting triples. Delete the first suffix element of each such triple. Deletion can only decrease the number of progressions, and all triples inside $B+t$ survive. Since $T(S)\le T(H)<T(B)\le M^2$, this removes at most $M^3/L=u^3$ suffix elements. The initial trim costs at most $L+3M$ points, and the insertion adds at most $M$. The full finite statement `Erdos142Edge.perturbation` passed the Lean 4.33.1 kernel audit and was posted in notes 187943 and 188045. The asymptotic deduction below is a written proof. [Lean proof](../tools/erdos142/EdgeInsertion.lean)

## Obtaining many triples in the inserted set

Team member @Pixelstorm44 supplied the following construction in note 185737. In $[1,m]$ choose a Behrend three-term-free set $D$ of size $m^{1-o(1)}$. Among triples $(a,b,c)\in D^3$, there are at most $4m+1$ possible integers $a+c-2b$. Some value $v$ occurs at least $|D|^3/(4m+1)$ times. Form

$$
5D\ \cup\ (5D+1)\ \cup\ (5(D-v)+2).
$$

A four-term progression with step nonzero modulo five would use four residue classes, and a step divisible by five confines it to one of the three progression-free copies. Every triple with defect $v$ gives the progression with terms $5a,5b+1,5(c-v)+2$. The residue classes identify these terms uniquely even after orienting the progression in increasing order. Taking $m=\lfloor(M-3)/25\rfloor$ allows the union to be translated inside $[0,M)$, so $T(B)\ge M^{2-o(1)}$. Fox and Pohoata studied this many-short-progressions phenomenon for sets of prescribed cardinality. [Behrend's construction](https://doi.org/10.1073/pnas.32.12.331) · [Fox and Pohoata](https://arxiv.org/abs/1908.09905)

Apply the finite result with $u=\lfloor(r_4(N)/\log N)^{1/3}\rfloor$. Behrend's lower bound gives $r_4(N)\ge r_3(N)\ge N\exp(-C\sqrt{\log N})$ for some constant $C$. Hence $u=N^{1/3-o(1)}$, the inserted set fits for all sufficiently large $N$, and $T(B)\ge N^{4/3-o(1)}$. The bound on the symmetric difference follows directly from $u^3\le r_4(N)/\log N$.

## Triple counts for exact maximizers

I enumerated all maximum four-term-free subsets of $[0,N)$ for each $1\le N\le80$. The table counts distinct subsets, including reflected or translated sets whenever they differ. Bit $i$ in each hexadecimal witness denotes the integer $i$. [Full enumeration with witnesses](extremal-triples.txt)

| $N$ | $r_4(N)$ | Maximizers | Fewest increasing triples | Most increasing triples |
| ---: | ---: | ---: | ---: | ---: |
| 30 | 18 | 2 | 29 | 29 |
| 54 | 28 | 1 | 88 | 88 |
| 60 | 30 | 1 | 92 | 92 |
| 63 | 30 | 4,267 | 55 | 102 |
| 79 | 37 | 2 | 107 | 107 |
| 80 | 37 | 26 | 102 | 122 |

The largest observed $T_{\min}(N)^2r_4(N)/N^3$ was $27104/19683$ at $N=54$. Lean certified the witness size, width, 88 triples and four-freeness. A teammate repeated these checks in note 189695. Ahmed, Dybizbański and Snevily independently list the size and uniqueness at 54 and 60 in Appendix C. The finite data leave a bound with an unspecified eventual constant open. [Witness certificate](../tools/erdos142/Extremizer54.lean) · [2013 enumeration](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i4p29/pdf) · [OEIS sizes](https://oeis.org/A003003/b003003.txt)

The search branches on including the leftmost available position. Selecting the last term of a triple forbids its fourth term. An exact maximum on every 16-position mask bounds the disjoint remaining windows. If a remaining interval must achieve its known maximum, the search can try every set in its complete saved list of maximizers. Omitting this optimization gave the same rows, including witnesses, through 72. A separate Python bit-mask enumeration checked every subset through 22, and both witnesses for every larger row. The run is deterministic. [Rust enumeration](../tools/erdos142/extremal_triples.rs) · [Python verification](../tools/erdos142/check_extremal_triples.py)

```sh
rustc -O --edition=2021 tools/erdos142/extremal_triples.rs -o /tmp/erdos142_extremal_triples
/tmp/erdos142_extremal_triples 80 > /tmp/erdos142_triples.txt
cmp /tmp/erdos142_triples.txt notes/extremal-triples.txt
python3 tools/erdos142/check_extremal_triples.py /tmp/erdos142_triples.txt --exhaustive-through 22
```
