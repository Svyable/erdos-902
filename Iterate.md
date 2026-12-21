# A ninth step for Schütte's tournament problem

Let D(A) be the set of vertices beating all of A. Write ν(j) for the
minimum of |D(A)| on j-sets. The tournament has order N ≥ n and every
n-set has a common predecessor. All results below concern ordinary
tournaments.

## Result and verification boundary

The argument below gives a lower limit at least 0.7715233 for
f(n)/(n 2^n), using the level-eight result in
[Zeel Patel, *Two counts*, 15 December 2026](https://zeel-patel-math.vercel.app/overlap.pdf),
p. 2. The improvement over 1975099/2560000 is 81/320000000.
The order of growth remains open.

* The unconditional Lean theorem `iterated_f` gives, for s ≥ 10,

      f(s+5) + 1 ≥ (floor(243228 s / 10000) + 16) 2^s.

  This has leading coefficient 0.7600875. It improves the prior formal
  bound here and falls short of the strongest paper bounds.
* `tournament_overlap` proves the finite simultaneous counts from
  actual tournament hypotheses. It uses no asymptotics.
* `eventual_transfer` proves the stronger conclusion from the explicit
  eventual hypothesis `EighthProfile`. The implication is kernel checked.
  The derivation of that hypothesis from finite counts by entropy and
  passage to the limit is **not formalized**. It is the external mathematical
  input, not a new Lean axiom. No independent acceptance is claimed.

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
