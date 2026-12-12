/-
  Erdős Problem 902 — Challenge (Palomar-style package).

  Definitions and theorem statement copied verbatim from
  `FormalConjectures/ErdosProblems/902.lean` and
  `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`
  (google-deepmind/formal-conjectures, `main`
  9c07ad104a66d835e6318480010d5c17f940adec, fetched live 2026-12-12;
  Apache License 2.0), where `erdos_902.variants.f_two` is still
  `sorry` with no `formal_proof` link. A Palomar registry scan on
  2026-12-12 (q=erdos_902) found no entry.

  Classical result (Erdős 1963), formalized from first principles in
  `Solution.lean` — not new mathematics, not a novel resolution.
  `Solution.lean` does not import this file (Palomar convention: the
  comparator checks the two agree).
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

namespace Digraph

variable {V : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace Erdos902

/-- `HasPropertyS G n` is Schütte's property $S_n$ [Er63c]: every set `E` of `n` vertices is
dominated by a vertex outside it, that is, some vertex `x ∉ E` has an edge to every vertex of
`E`. -/
def HasPropertyS {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∀ E : Finset V, E.card = n → ∃ x ∉ E, ∀ e ∈ E, G.Adj x e

/-- $f(n)$: the least number of vertices of a tournament with property $S_n$.

A tournament with fewer than $n$ vertices has no set of $n$ vertices, so it has property $S_n$
vacuously; the condition `n ≤ m` excludes this case. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}

/--
It is easy to check that $f(1)=3$ and $f(2)=7$.

This is the statement for $f(2)$.
-/
theorem erdos_902.variants.f_two : f 2 = 7 := by
  sorry

end Erdos902
