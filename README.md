# Erdős 902 — tournament lower bounds

[Dual.lean](Dual.lean) proves `Erdos902.schutte_dual` for
ordinary tournaments. For every n ≥ 5,000,000,000,000,

    f(n) ≥ (77153268 / 100000000) n 2^n.

The proof extends the counting method of Vittal Mukunda and Zeel Patel
by combining the two entropy inequalities directly at level three and
propagating the gain through ten levels. See
[proof, attribution and replay](Iterate.md). The order of growth remains open.

[GrowthBarrier.lean](GrowthBarrier.lean) limits what iteration of these
two normalized counts can prove at **any** depth. The resulting ceiling
of 4/5 applies to the method. See the [short proof and scope](GrowthBarrier.md).

The original registry package below concerns only f(2).

## Original registry package for f(2)

`f(n)` is the least number of vertices of a tournament with Schütte's
property `S_n` (every `n`-set is dominated by a vertex outside it).
Definitions and statement are copied verbatim from
google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/902.lean` and
`FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`,
`main` `9c07ad104a66d835e6318480010d5c17f940adec`, fetched live
2026-12-12, Apache-2.0), where `erdos_902.variants.f_two` is `sorry`
with no `formal_proof` link. A Palomar registry scan on 2026-12-12
(`q=erdos_902`) found no entry. This package proves, in Lean 4 /
Mathlib `v4.33.1`:

| Theorem | Statement | Source |
|---|---|---|
| `Erdos902.erdos_902.variants.f_two` | `f 2 = 7` | Erdős 1963 [Er63c] |

Outside this registry package are the main problem (open, estimate `f(n)`), `f_one`,
`erdos_lower` (`2^(n+1)-1 ≤ f n`), `erdos_upper`, `szekeres_f_three`,
`szekeres_lower`.

## Proof

- **Upper bound `f(2) ≤ 7`:** Erdős's cyclic tournament on `Fin 7`,
  `a → a+1, a+2, a+4 (mod 7)` (same construction as
  formal-conjectures' test lemma `f_two_le`, re-proved here); the
  `S₂` check is a finite `decide` over pairs.
- **Lower bound `7 ≤ f(2)`:** in any `S₂` tournament on `m ≥ 2`
  vertices, every vertex `a` has indegree ≥ 3: dominating `{a, b}`
  for `b` an in-neighbour of `a` gives a second in-neighbour beating
  `b`, and iterating gives a third, distinct by tournament
  antisymmetry (the in-neighbourhood of `a` inherits `S₁`). But the
  indegrees sum to `m(m-1)/2`, so `3m ≤ m(m-1)/2` and `m ≥ 7`.

No `sorry`, no `native_decide`, no custom axioms; `decide` only on
concrete `Fin 7` facts. `#print axioms` gives exactly
`[propext, Classical.choice, Quot.sound]`.

## Verify the original registry package

```bash
lake exe cache get
lake build
python3 scripts/check-statements.py   # also under python3 -O
lake env lean Solution.lean           # axiom audit line
```

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
