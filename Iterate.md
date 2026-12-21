# Schütte's tournament problem

## The shared entropy bound

For every n ≥ 5,000,000,000,000, [Dual.lean](Dual.lean) gives

    100000000 f(n) ≥ 77153268 n 2^n.

This raises the coefficient by 0.00000658 over the previous ten-level
certificate and by 0.000009633125 over Patel's 1975099/2560000.
The threshold is sufficient. Optimality, historical priority and the
order of growth are separate questions.

### Why the same fraction matters

The two counts in Patel's *Two counts* describe the same marked sample.
Write u for the fraction marked and E(m,u) for the entropy of a cell of
mass m with marked mass u. Put F(x) = E(x,1). In [Pressure.lean](Pressure.lean),
`Shared` keeps the following inequalities with one common u.

    F(x)+F(y) ≤ L+E(z,u)+E(x−z,1−u)+F(y−t)
    F(x)      ≤ L+E(z−t,u)+E(x−y−z+t,1−u)

Here x is the initial pool size divided by n, y and z are the two
successor pool sizes divided by n, t is their normalized intersection,
and L includes the finite counting error. Patel supplies the shared
counts. The change here is how we extract a contradiction from them.

[Shared.lean](Shared.lean) uses the standard cross-entropy upper bound

    E(m,u) ≤ u log(1/p) + (m−u) log(1/(1−p)).

It holds for every 0 < p < 1, including when either cell is empty.
Choose a separate p for each of the four cells, near its predicted
marked proportion. Multiply the first count by 0.783176 and add the
second. Their u coefficients nearly cancel. We keep the residual
and bound it using 0 ≤ u ≤ 1.

For x ≤ 5.664255, the ordinary entropy bound confines x to [5.5,5.664255]
and y to [2.56218338,2.5701]. A tangent to F(y−t) and a chord under F(y)
give one affine bound on this entire interval. The resulting weighted
inequality is impossible. The fraction replay checks the margin over
an enlarged box and shows the certificate fails if the two occurrences
of u may be chosen separately. That control concerns this certificate
only. It does not construct a tournament.

### What the two counts cannot prove

[Barrier.lean](Barrier.lean) proves the complementary statement. Fix
b = 2.56218338 and c = 1. For any nonnegative slack, no `SharedCut`
at these inputs can reach 5.664270. Even with L = log 2, the point

    (x,y,z,t,u) = (5.664270, 2.56682222, 2.56218338, 1, 0.483909123)

satisfies both inequalities. The proof encloses the seven entropy
values using rational sums and derives compatibility from those same
counts. Together with `direct3` this brackets the limiting scalar
threshold to width 0.000015. A higher target at these inputs needs a
constraint that excludes this feasible point. This is a limitation of
the relaxation, with no upper bound on f(n) implied.

### Reusing the final step

`shared_step` accepts an exclusion that uses the original counts.
`fixed_step` recovers the earlier quadratic interface. At depth i ≥ 1,
an `AtLevel` bound a ≥ 1 and n ≥ i+1 suffice for `level_transfer` to
give k n 2^n ≤ d f(n) whenever k ≤ d and

    k n 2^(i+1) + d(i+4) ≤ d(2 a n + n).

This makes the finite loss explicit at arbitrary depth. The new chain
uses the direct argument at depth three and the earlier alternating
estimates with updated parameters thereafter. At depth ten it gives
a = 789.549468999. The transfer leaves room to round down to 0.77153268.
The earlier ten-level and ninth-step results are retained below.

## Earlier ten-level bound

For every n ≥ 5,000,000,000,000 the new bound is

    10000000 f(n) ≥ 7715261 n 2^n.

[Effective.lean](Effective.lean) states the integer inequality in
`schutte_effective` and its eventual real form in `schutte_ten`.
The coefficient exceeds Patel's 1975099/2560000 by 977/320000000.
The order of growth remains open.

## What changes at level three

Keep the intersection of the two witness pools in the simultaneous
counts. Their compatibility inequalities hold for every pair of positive
radii on the **same** pools. This lets us observe the normalized first
pool size y before selecting the second radius. In [Ten.lean](Ten.lean)
the tangent point stays at 2.566812 and the first radius at 0.0316363.

| Range of y | Second radius |
| --- | --- |
| 2.56218338 to 2.566 | 0.02189904 |
| 2.566 to 2.5676 | 0.02037629 |
| 2.5676 to 2.569954 | 0.01884336 |

The chord argument bounds the cost on each closed interval by its
endpoint checks. Either choice works at a shared endpoint. Above the
last endpoint the ordinary entropy bound suffices. The middle radius
alone fails the full-interval endpoint test with these parameters.
The exact fraction replay in `scripts/check-ten.py` checks this control.

## From ten levels to a finite theorem

In the only difficult case N = f(n) ≤ n 2^n, a failing level has pool
size r ≤ 800n. Since r+1 ≤ 1024n and log 2 ≤ 0.7, the error above log 2
is at most (12 log n + 88)/n. Applying log x ≤ x−1 to x = n/2^40
bounds this by 12/2^40 + 412/n, below the common slack 10^(-10)
at the stated cutoff and thereafter. The cutoff is sufficient and
has not been optimized.

Alternating ordinary and overlap estimates through level ten gives
at least h = ceil(789.54275266 n) common predecessors for each (n−10)-set.
With s = n−11 the paired bound gives N+1 ≥ (2h+s−2) 2^s.
The leading coefficient is 790.04275266/1024. Rounding it down to
0.7715261 absorbs both the subtraction and the extra unit.

## Earlier ninth-step bound and attribution


Let D(A) be the set of vertices beating all of A. Write ν(j) for the
minimum of |D(A)| on j-sets. The tournament has order N ≥ n and every
n-set has a common predecessor. All results below concern ordinary
tournaments.

## Result and verification boundary

The argument below gives a lower limit at least 0.7715233 for
f(n)/(n 2^n), by formalizing and extending the level-eight argument in
[Zeel Patel, *Two counts*, 15 December 2026](https://zeel-patel-math.vercel.app/overlap.pdf),
p. 2. The improvement over 1975099/2560000 is 81/320000000.
The order of growth remains open.

* The unconditional Lean theorem `iterated_f` gives, for s ≥ 10,

      f(s+5) + 1 ≥ (floor(243228 s / 10000) + 16) 2^s.

  This has leading coefficient 0.7600875. It improves the prior formal
  bound here and falls short of the strongest paper bounds.
* `tournament_overlap` proves the finite simultaneous counts from
  actual tournament hypotheses. It uses no asymptotics.
* [Odd.lean](Odd.lean) proves `eighth_profile` and then `schutte_lower`.
  The final theorem has no profile, scalar-certificate or neighborhood premise.
  It applies to the repository's FC-style `f`. It gives no explicit threshold
  for “sufficiently large” and makes no claim of external acceptance.

## How the finite counts imply the profile

1. [Entropy.lean](Entropy.lean) bounds the error in log binomial coefficients
   with the logarithm tangent inequality applied to successive factorials.
   The same bound works at zero and at the full row. In a pool of size r
   the two counts share a total allowance of 11(1+log(r+1)).
2. [Deficit.lean](Deficit.lean) proves that binary entropy plus twice the
   square of its argument is concave on the closed unit interval. Applied
   to the marked and unmarked populations, this bounds the squared
   deviation of the observed overlap from its expected value.
3. [Pressure.lean](Pressure.lean) eliminates the shared marked count.
   In units of n, the relevant difference is (z−t)/(x−y) − z/x. Both
   estimates use the same y,z,t, for every pair of positive radii.
4. [Steps.lean](Steps.lean) bounds the normalized logarithmic allowance
   uniformly for r ≤ 200n. Every potentially violating pool is in this
   range. This gives a direct induction on the seven levels, without
   selecting convergent subsequences.
5. [Rates.lean](Rates.lean) and [Cuts.lean](Cuts.lean) certify the four
   ordinary steps using upper and lower logarithm series bounds.
   [Odd.lean](Odd.lean) handles the other three by a supporting line
   for the geometric term and a chord for F(y). Both endpoint tests
   allow an excess of 10⁻¹⁰ above log 2. The first two right endpoints
   are tightened to 2.571183 and 11.844412. Lean checks the rational
   partial sums and the tails. The Python checks are independent diagnostics.

## Replay

From a checkout with the pinned toolchain, run the following commands.
The final file restates the bound without using intermediate predicates.

```bash
set -e
lake exe cache get
lake build
for module in Szekeres Pool Paired Variance Iterate Overlap Entropy Rates Deficit Pressure Steps Cuts Odd Ten Effective Shared Dual
do
  lake env lean -o ".lake/build/lib/lean/$module.olean" "$module.lean"
done
lake env lean Barrier.lean
lake env lean ReplayBound.lean
python3 -O scripts/check-chord.py
python3 -O scripts/check-ten.py
python3 -O scripts/check-dual.py
```

## Proof of the improvement

Take minimizing tournaments. Restrict to n with f(n) ≤ n 2^n, as all
other orders already satisfy the target. Patel's proof gives

    liminf ν(n−8)/n ≥ 197.00990

along every such sequence. For ordinary tournaments this also follows
from his bipartite formulation by breaking ties from the first copy
toward the second, so the common predecessors on the first side's
sets correspond exactly to the original ones. Thus eventually
ν(n−8) ≥ floor(197.00989 n). The strict slack here matters. A liminf
does not by itself supply the endpoint at each finite n.

Put s=n−10, h=floor(197.00989 s), k=floor(0.50016 s)−3.
Apply the variance split of [Variance.md](Variance.md) with m=s+2.
The budget holds because 46 × 197.00989 × 0.00032 < 3, with the
subtracted three absorbing lower-order terms. The small branch
already gives N ≥ (h+m)2^m + m. Otherwise ν(m−1) ≥ 2h+k+1
and the paired bound applies. Consequently

    N+1 ≥ (4h+2k+s) 2^s
        ≥ (floor(790.03988 s) − 12) 2^s.

Dividing by n 2^n gives 790.03988/1024 = 0.7715233203125 in the
limit. For an exact eventual bound we round down to 0.7715233. The
arithmetic holds from n=400000010 provided the profile holds there.
This is not a claimed effective onset of the external profile.

The improvement uses the ninth step's quadratic correction. A strict
gain after any fixed truncation is already implicit in the strict
convexity on page 2 of Patel's paper. We claim an explicit transfer
and implementation, not priority for this observation.

## Checking the inputs

The one-step extension count includes the internal common predecessors.
At the empty subset their number is the entire pool p. This pays for
replacing c(0) by c(0)−1 before lifting p to a uniform cutoff. Also
c(0)=N−|A|. At later rows the variance estimate uses nonnegativity
alone. The three successive splits in Iterate.lean repeat this charge
at each new starting pool. The additive charge alone cannot improve the
leading coefficient.

For the separate two-choice argument, H(U) is the set of members of
R=D(S) that beat the chosen predecessor of U. Choose U inside R and
W inside H(U), both of size n. First fix y=|H(U)| by averaging, then
fix z=|H(W)|, t=|H(U)∩H(W)| and u=|U∩H(W)| together. Each averaging
costs at most |R|+1 per scalar. With the second pool fixed, split U
inside and outside that pool. With the first pool fixed, W determines
the second pool and U avoids the first. Therefore the same u marks the
part of U inside the second pool minus the first. The vertices chosen
for U and W are distinct since W is nonempty and avoids H(W).
This explains why the lower bound at level |S|+2 applies to t.

The script scripts/check-iterate.py checks the numerical inequalities
on pages 2–4 independently using enclosing decimal logarithms and
rational arithmetic. It reverses the derivative enclosure when
evaluating a tangent to the left of its base point. It also tests
400,000 integer budgets. These checks are auxiliary, not proof terms.

The extension method builds on Vittal Mukunda's [November preprint](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/schutte-paper-v1/paper/schutte_lower_bounds.pdf).
The simultaneous counts, input constants and tangent method are Patel's.
