# Opposite levels in Schütte tournaments

Suppose every n-set in a tournament of order $N\ge n\ge2$ has at least $t\ge1$ common predecessors. Set $H=\max(n+t,2t+1)$. [Paired.lean](Paired.lean) gives

$$N+1\ge (2H+n-4)2^{n-2}.$$

For one predecessor this says $f(n)\ge (3n-2)2^{n-2}-1$. Ordinary doubling gives $(2H+2)2^{n-2}-1$. Keep the larger estimate below six. The two agree at six, and the new gain from seven onward is $(n-6)2^{n-2}$.

## Proof

Write $D(A)$ for the vertices beating every member of $A$. Suppose every $(s+1)$-set has at least $h\ge s+2$ predecessors. We show $N+1\ge(2h+s-2)2^s$.

Ordinary doubling suffices for $s\le4$. Otherwise put $k=\lfloor(s-2)/2\rfloor$ and $P=2h+k$. If every $s$-set has at least $P+1$ predecessors, use induction one level down. The inequality $2k\ge s-3$ pays for this step.

Otherwise fix an $s$-set $A$ with $R=D(A)$ of size $p\le P$. Doubling gives $p\ge2h+1$. Let $c_j$ be the minimum number of predecessors outside $A$ over all $j$-subsets of $R$. Each candidate misses at least $h$ possible extensions because the common predecessors of $A$ together with that candidate beat it. Counting extensions of a minimizing set gives

$$(p-j)c_{j+1}\le(p-j-h)c_j.$$

The inequality remains true at $P$ since $c_{j+1}\le c_j$. Pair indices $j$ and $2k+2-j$. Their denominators $x,y$ sum to $2h-2$, so $xy\le(h-1)^2$ and

$$h(h+x)(h+y)\ge4(h+1)xy.$$

Each of the $k+1$ pairs contributes at least $4(1+1/h)$ and the middle step at least two. Keeping the linear term of the product and using ordinary doubling to reach level $2k+3$ gives

$$N\ge c_0\ge2^{2k+3}(1+(k+1)/h)c_{2k+3}\ge 2^{s+1}(h+k+1).$$

This proves the small-neighborhood case. Now take $s=n-2$ and $h=H$ using [Szekeres.lean](Szekeres.lean).

## Construction and checks

[Blowup.lean](Blowup.lean) replaces each vertex of a minimum single-witness example by a transitive tournament of order $t$. Project any target set onto the base, extend to $n$ base vertices and lift a common predecessor. Its whole fiber works. The resulting order is $t f(n)$.

[Pool.lean](Pool.lean) also charges internal candidates for missing themselves. [Rounded.lean](Rounded.lean) checks the resulting ceilings. For $n=7,t=5$, assuming order below 1050 forces at least 14, 31, 64, 130 and 262 predecessors at levels 6 through 2 respectively. Doubling twice forces at least 1051 vertices under that assumption. This argument does not exclude 1050 itself.

| n | Lean lower bound for f(n) | Mukunda, Table 1 | Patel, Theorem 2 |
|---|---:|---:|---:|
| 5 | 122 | 121 | 124 |
| 6 | 282 | 281 | 284 |
| 7 | 666 | 665 | 668 |
| 8 | 1498 | 1485 | 1500 |
| 9 | 3418 | 3388 | 3420 |
| 10 | 7495 | 7398 | 7505 |
| 11 | 16607 | 16569 | 16617 |
| 12 | 35974 | 35655 | 35984 |
| 13 | 78584 | — | — |

Dashes mean outside those tables. The Python control tests candidate pool sizes directly, checks the opposite pairs and tests the Paley tournaments on 7, 19 and 67 vertices. Surviving a numerical test does not prove existence.

## Attribution and scope

* [Vittal Mukunda, November 2026](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/8db8c4b57c9ac97bce1029cc3f9cdd6bb13f899b/paper/schutte_lower_bounds.tex) gives the cross-level argument and an asymptotic coefficient near 0.76950.
* [Zeel Patel, December 13, 2026](https://gist.github.com/Kapersky1337/5dc6b7804f0a0fcea5db54c5724e9e57) uses Schönheim-style one-point ceilings and additional constraints. The working note proposes a coefficient above 0.77.
* Our coefficient for one witness is 0.75. The focus is an elementary finite argument uniform in the multiplicity, with Lean verification. Priority for the pairing and multiplicity formula remains unconfirmed. The asymptotic order remains open.

AI-assisted development. The original Comparator challenge covers only $f(2)$.
