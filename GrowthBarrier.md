# Why two counts alone cannot settle the growth question by a larger lower bound

Let f(n) be the least tournament order with property S_n. The open
problem asks for its order of growth. The [current lower bound](Iterate.md)
has scale n 2^n. The classical random-tournament upper bound has scale
n² 2^n. See [Erdős problem 902](https://www.erdosproblems.com/902)
and [Patel's two counts](https://zeel-patel-math.vercel.app/overlap.pdf).

## A limitation theorem

[GrowthBarrier.lean](GrowthBarrier.lean) defines `Derived i a` by four
rules. Start from (0,0) and (1,1), weaken a coefficient, or derive a
new coefficient by excluding the normalized shared entropy constraints
from two previous levels. The slack can be any nonnegative number and
can change at each step. The derivation can branch. No computability or
tangent restriction is imposed on the proof of exclusion.

For every such derivation, `growth_barrier` gives

    (a + 1/2) / 2^i < 4/5.

In particular, `transfer_barrier` shows that every rational coefficient
k/d certified by the finite budget in `level_transfer` satisfies 5k < 4d
for n,d positive. This holds even if the derivation and depth are chosen
afresh for each n. The quadratic interface is included via
`Derived.relaxed`. The replay `derived_ten` derives the actual current
depth-ten input from the rules.

This is a theorem about a proof method. It gives no upper bound on f,
and 4/5 is a convenient ceiling with no optimality claim. The argument
does not cover all uses of the underlying finite counts. Extra constraints,
a stronger initial level, or a different transfer require separate analysis.

## What if a different proof supplies better levels?

`bounded_restart` treats a sequence with arbitrary external inputs,
including infinitely many. If the external inputs satisfy

    aᵢ + 1.15 ≤ M 2^i

for a common M ≥ 26, and every other step is a shared-count exclusion
with nonnegative slack, then **every** level satisfies this same bound.
The proof uses the independent construction starting from the larger
envelope M 2^i − 1.15 at every index. The constant 26 simply puts the
whole envelope in the analytic range.

Any fixed finite set of improved coefficients admits such an M.
Thus even a large finite improvement followed by unlimited two-count
iteration cannot by itself give an unbounded factor over n 2^n. This
conclusion requires a uniform M if the inputs depend on n. The specific
4/5 ceiling above applies only to the original two initial levels.

## The proof in five minutes

Build a sequence of numbers that no derivation can exceed. To stop a
claimed improvement it suffices to produce one feasible point for the
two counts at the proposed ceiling. The point need not come from a
tournament. At the next step the two input inequalities are lower
bounds, so the same feasible point works for all weaker inputs.

Set B₀ = 0, B₁ = 1. At each of the first four steps set x = Bᵢ,
y = z = Bᵢ₋₁ and t = Bᵢ₋₂. [Seeds.lean](Seeds.lean) checks both counts
at L = log 2 using the following shared marked fractions.

| i | Bᵢ | u |
|---|---:|---:|
| 2 | 2.565 | 0.639 |
| 3 | 5.69 | 0.4574 |
| 4 | 11.9 | 0.5032 |
| 5 | 24.45 | 0.4867 |

The rest is one construction. For b = Bᵢ with i ≥ 5, put

    x = Bᵢ₊₁ = 2b + 1.15,    y = z = b,    u = b/x,    t = bu.

The overlap t is exactly what independent membership in the two
pools predicts. It exceeds the required previous input. At i = 5
check this directly. Thereafter Bᵢ₋₁ = (b − 1.15)/2 ≤ b²/x.

Write E for cell entropy and F(m) = E(m,1). Homogeneity gives

    E(ru,u) + E(r(1−u),1−u) = F(r).

Apply this once with r = x and once with r = x−b. The two counts
reduce to F(b) − F(b−t) ≤ log 2 and F(x) − F(x−b) ≤ log 2.
[Independent.lean](Independent.lean) proves these for every real b ≥ 24.
The first term and geometric remainder of the log series give

    1 − 1/(2m−1) ≤ F(m) − log m ≤ 1 − 1/(2m).

Using log q ≤ q−1 at q = m/(2k), it suffices to show

    (2k−m)/(2k) + 1/(2m) ≥ 1/(2k−1)

for (m,k) = (b,b−t) and (x,x−b). Clearing denominators gives
polynomials with positive coefficients in b−24.

Finally Bᵢ = (4/5) 2^i − 1.15 for i ≥ 5. Induction on the derivation
gives a ≤ Bᵢ. The first five levels also satisfy Bᵢ + 1/2 < (4/5) 2^i.

## What a new count must add

An extra variable for a triple intersection alone does not test the
tail mechanism. Independent pool memberships already give consistent
pair and triple intersection sizes. A promising test is whether a
single choice of common predecessors can satisfy the associated
sample counts across several pools simultaneously. The construction
above makes no such global choice.

## Replay

After building the modules in [Iterate.md](Iterate.md) through Dual,
run these commands with the repository toolchain.

```bash
set -e
for m in Independent Seeds
do
  lake env lean -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done
lake env lean GrowthBarrier.lean
python3 -O scripts/check-envelope.py
```

The script uses independent rational enclosures for the seeds,
rejects a perturbed marked fraction, and checks the continuation
through depth 100. Lean proves the unbounded-depth statement.
