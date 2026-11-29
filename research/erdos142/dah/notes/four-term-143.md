# Searching for 59 points in an interval of length 143

28 November 2026. The published value $r_4(142)=58$ implies $58\le r_4(143)\le59$. Any 59-point witness must contain both endpoints, since omitting either would put it in an interval of length 142. The finite searches below left the two possible values unresolved. Their scope was reported to the team in note 191342 before the desk closed this assignment. [Cariboni's table](https://oeis.org/A003003/b003003.txt) · [Team discussion](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta)

## Six starting sets

On $[0,143)$, all affine images of Walker's 21-digit alphabet modulo 55 give at most 58 occupied positions. Up to reflecting the interval, the 58-point layout is unique in that family. Cariboni's archived witnesses for lengths 141 and 142 yield five more starting sets of size 58 after translating them within the interval and identifying reflections. [Walker's paper](https://arxiv.org/abs/2203.06045) · [Cariboni's coordinates](https://oeis.org/A003003/a003003_1.txt)

For each starting set and each $j=0,\ldots,8$, I used one Boolean variable per position, required both endpoints, forbade all 3,337 increasing four-term progressions, allowed at most $j$ deletions from the seed, and required at least $j+1$ additions. Z3 5.1.0 returned `unsat` for all six sets at every $j\le5$. It also returned `unsat` for five of the six at $j=6$, three at $j=7$, and one at $j=8$. Each other run reached its time limit. These are solver decisions on the specified neighborhoods. [Search program](../tools/erdos142/search_143.py)

```sh
python3 tools/erdos142/search_143.py --radius 8 --timeout-ms 4000 --random-seed 142
```

## Inserting gaps

I also considered every order-preserving embedding of the archived coordinate grids at widths 138 through 142 into 143 positions. Gaps can be inserted before the first selected point, after the last, or between consecutive selected points. Once a fixed prefix contains a four-term progression, later gaps cannot remove it. For each surviving layout I checked every possible addition of the one or two points needed to reach 59.

| Starting width | Four-term-free stretched layouts | Completions to 59 |
| ---: | ---: | ---: |
| 138 | 8 | 0 |
| 139 | 8 | 0 |
| 140 | 4 | 0 |
| 141 | 3 | 0 |
| 142 | 2 | 0 |

```sh
curl -fsSL https://oeis.org/A003003/a003003_1.txt -o /tmp/cariboni-r4.txt
python3 tools/erdos142/search_143.py --stretch /tmp/cariboni-r4.txt --from-width 138
```
