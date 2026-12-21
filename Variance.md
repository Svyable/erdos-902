# Keeping the variance in the extension count

For n = s+3, s ≥ 4, the finite theorem `variance_f` proves

    f(n) + 1 ≥ (5s + 16 + 2 floor((49s − 138)/92)) 2^s.

The coefficient of n 2^n tends to 279/368. For example at n = 103,
the multiplier of 2^100 rises from 614 to 618. Use the maximum with
the paired and rounded bounds, especially at small orders.

## Argument

Write m = s+2. Suppose every m-set has h common predecessors or more,
where h ≥ m. Split at 2h+k. If all (m−1)-sets exceed the cutoff,
apply the previous paired theorem to them. Otherwise take the common
predecessors R of one such small set A. Let c(j) minimize the number
of common predecessors outside A among j-subsets of R. Extension
counting gives, for d = k−j,

    2 c(j+1) ≤ c(j) (1 + d/(2h+d)).

The denominators are positive. Since 9d ≤ 5h,

    d/(2h+d) ≤ d/(2h) − 9d²/(46h²).

The discarded term has sign determined by d²(5h−9d), including when d
is negative. Exponentiate the upper bound using 1+x ≤ exp(x). The
polynomial potential in Lean sums the exponents after scaling by 92h².
Completing a square shows the sum is at most −m/h whenever

    46h(2k+5)+3 ≤ 3m²+46hm.

As c(m) ≥ h and c(0) ≤ N, this yields N ≥ (h+m)2^m. Both branches give
N+1 ≥ (4h+2k+s)2^s. The theorem variance_multiple chooses h and k for
every positive multiplicity. For one witness we use h=s+4 and round
the cutoff only once.

## Scope and checks

This improves this repository's 3/4 coefficient. The extension-chain
method has prior art. See [Mukunda](https://erdosproblemaday.com/submission/gntmsr)
and [Patel's working note](https://gist.github.com/Kapersky1337/5dc6b7804f0a0fcea5db54c5724e9e57).
Both report stronger asymptotic single-witness bounds. No priority,
resolution of Erdős 902, or registry acceptance is claimed.

Run `python3 -O scripts/check-variance.py` to test the integer recurrence
independently of the exponential estimate. The control outside the budget
shows that arbitrarily enlarging the cutoff can cause expansion. The Lean
proof uses the actual tournament extension lemma and needs no numerical oracle.
