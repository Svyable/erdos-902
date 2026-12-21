# Counting fresh common dominators

For a tournament on at least n vertices, suppose every n-set has at least
t ≥ 1 common dominators. If n ≥ 1, then

    |V| + 1 ≥ (n + t + 1) · 2^(n−1).

## The extra factor

For any smaller set E, write D for its common dominators. Select as many
as possible up to n vertices of D. Extend that selection to n vertices
and choose a vertex y beating all of them. Now extend E together with y
to n vertices. Its t common dominators belong to D. None was selected,
because each beats y. Hence |D| ≥ min(n, |D|) + t, forcing |D| ≥ n+t.

Starting at level n−1, move down one level at a time. If all extensions
by one vertex have at least r common dominators, every vertex of D has
indegree at least r inside D. The average is (|D|−1)/2. Thus |D|+1
at least doubles on each step. The empty set has all vertices as dominators.

The nonvacuity condition matters. To realize every order parameter n, take
vertices (label, list), with n²+1 labels and lists of at most n labels.
A vertex beats another if it lists the other's label and the reverse
inclusion fails. Break remaining ties by a total order. Given n targets,
pick a label outside their lists and list their labels.

## Checks and scope

For n=3 and t=1 the bound gives 19. The tournament modulo 19 uses
nonzero quadratic residues as forward differences. Subtracting one
target reduces the upper-bound test to 361 pairs of offsets. Lean checks
this finite statement in the kernel. No primality hypothesis is needed.

The t=1 results are classical, due to Erdős (1963) and Szekeres and
Szekeres (1965). This AI-assisted formalization makes no priority claim
for the multiplicity extension or the existence construction. It does
not settle the asymptotic order of f. The repository's registered
Challenge still concerns f(2) alone. The extension declarations are
checked separately in CI and would need their own Comparator statements.

## Counting inside and outside the common neighborhood

Write p for the number of common dominators of any E of size less than n,
and m for the order of the tournament. Count pairs (A,y) where A consists
of n such dominators and y beats A. Then

    t C(p,n) ≤ (m−p) C(p−t,n) + p C(p−t−1,n).

At least t members of the pool beat y, by extending E together with y.
When y is itself in the pool, it also misses itself. This last subtraction
matters. With p=n+t the inequality gives m ≥ p + t C(p,n).
For example, n=7 and t=5 at p=12 would force m ≥ 3972, much more than
the global multiplicity bound of 831. This example is conditional on
attaining the minimum p. No existence at that size is claimed.

An independent check through six vertices gave 32,570 comparisons, with
26 equalities. The version omitting the extra subtraction had no equalities
in this sample. The incident-pair argument is elementary. Priority is unaudited.
