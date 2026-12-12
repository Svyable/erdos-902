/-
  Erdős Problem 902, variant `f_two`: `f 2 = 7`.

  Definitions and theorem statement copied verbatim from
  google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/902.lean`
  and `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`,
  `main` 9c07ad104a66d835e6318480010d5c17f940adec, fetched live
  2026-12-12; Apache License 2.0), where the variant is `sorry` with no
  `formal_proof` link; Palomar scan 2026-12-12 found no entry.

  Classical formalization (Erdős, *On a problem in graph theory*,
  Math. Gaz. 47 (1963)) — not new mathematics, not a novel resolution.
  Upper bound: Erdős's cyclic tournament `a → a+1, a+2, a+4 (mod 7)`
  (the same construction as formal-conjectures' test lemma `f_two_le`,
  re-proved here). Lower bound: in an `S₂` tournament every vertex has
  indegree at least 3 — the in-neighbourhood of `a` inherits property
  `S₁` (dominate `{a, b}`), and an `S₁` tournament has ≥ 3 vertices —
  while average indegree is `(m-1)/2`, forcing `m ≥ 7`.
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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

/-- Erdős's cyclic tournament on seven vertices has property `S₂`. -/
theorem seven_mem : 2 ≤ 7 ∧ ∃ G : Digraph (Fin 7),
    G.IsTournament ∧ HasPropertyS G 2 := by
  refine ⟨by norm_num, ⟨fun a b => b - a ∈ ({1, 2, 4} : Finset (Fin 7))⟩,
    ⟨by decide, by decide⟩, ?_⟩
  intro E hE
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hE
  have key : ∀ a b : Fin 7, a ≠ b → ∃ x, x ≠ a ∧ x ≠ b ∧
      a - x ∈ ({1, 2, 4} : Finset (Fin 7)) ∧ b - x ∈ ({1, 2, 4} : Finset (Fin 7)) := by
    decide
  obtain ⟨x, hxa, hxb, ha, hb⟩ := key a b hab
  refine ⟨x, by simp [hxa, hxb], fun e he => ?_⟩
  rcases Finset.mem_insert.1 he with rfl | he
  · exact ha
  · rw [Finset.mem_singleton.1 he]
    exact hb

/-- Any tournament with property `S₂` on `m ≥ 2` vertices has `m ≥ 7`:
every indegree is at least `3`, but the indegrees sum to `m(m-1)/2`. -/
theorem seven_le {m : ℕ} (hm : 2 ≤ m) {G : Digraph (Fin m)}
    (hG : G.IsTournament) (hS : HasPropertyS G 2) : 7 ≤ m := by
  classical
  -- Every pair has a dominator outside it.
  have dom : ∀ a b : Fin m, a ≠ b →
      ∃ x, x ≠ a ∧ x ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
    intro a b hab
    obtain ⟨x, hx, h⟩ := hS {a, b} (by simp [hab])
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ⟨x, hx.1, hx.2, h a (by simp), h b (by simp)⟩
  -- Indegree of every vertex is at least 3: three distinct in-neighbours
  -- obtained by successively dominating pairs containing `a`.
  have hindeg : ∀ a : Fin m,
      3 ≤ (Finset.univ.filter fun x => G.Adj x a).card := by
    intro a
    obtain ⟨c, hc⟩ : ∃ c : Fin m, c ≠ a := by
      have hne : (Finset.univ.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c, hc⟩ := hne
      exact ⟨c, (Finset.mem_erase.1 hc).1⟩
    have hdom1 := dom a c hc.symm
    obtain ⟨w1, hb0a_ne, hbc_ne, hba, hbc_adj⟩ := hdom1
    have hdom2 := dom a w1 (fun h => hG.1 a (h ▸ hba))
    obtain ⟨u, hxa_ne, hxb, hxa, hxb'⟩ := hdom2
    set w := w1 with hwdef
    have hdom3 := dom a u (fun h => hG.1 a (h ▸ hxa))
    obtain ⟨v, hya_ne, hyx, hya, hyx'⟩ := hdom3
    have hyb : v ≠ w := by
      rintro rfl
      exact (hG.2 u w hxb).1 hxb' hyx'
    have hsub : ({w, u, v} : Finset (Fin m)) ⊆
        Finset.univ.filter (fun z => G.Adj z a) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl
      exacts [hba, hxa, hya]
    have hcard : ({w, u, v} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hxb, Ne.symm hyb]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hyx]), Finset.card_singleton]
    exact hcard ▸ Finset.card_le_card hsub
  -- Sum of indegrees: `2 * ∑ indeg = m * (m - 1)`.
  have hsum : 2 * ∑ a : Fin m, (Finset.univ.filter fun x => G.Adj x a).card
      = m * (m - 1) := by
    have h1 : ∀ a : Fin m, (Finset.univ.filter fun x => G.Adj x a).card
        = ∑ x : Fin m, (if G.Adj x a then 1 else 0) := by
      intro a; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hswap : (∑ a : Fin m, ∑ x : Fin m, (if G.Adj x a then 1 else 0))
        = ∑ a : Fin m, ∑ x : Fin m, (if G.Adj a x then 1 else 0) := by
      rw [Finset.sum_comm]
    have hrow : ∀ a : Fin m,
        (∑ x : Fin m, (if G.Adj x a then 1 else 0))
          + (∑ x : Fin m, (if G.Adj a x then 1 else 0)) = m - 1 := by
      intro a
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ x ∈ (Finset.univ : Finset (Fin m)),
          (if G.Adj x a then 1 else 0) + (if G.Adj a x then 1 else 0)
            = if x = a then 0 else 1 := by
        intro x _
        by_cases hxa : x = a
        · subst hxa; simp [hG.1]
        · have hiff := hG.2 a x (Ne.symm hxa)
          by_cases h : G.Adj a x
          · simp [hxa, h, hiff.1 h]
          · have h2 : G.Adj x a := by
              by_contra hc
              exact h (hiff.2 hc)
            simp [hxa, h, h2]
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
      have herase : (∑ x ∈ Finset.univ.erase a, if x = a then 0 else 1)
          = m - 1 := by
        rw [Finset.sum_congr rfl
            (fun x hx => if_neg (Finset.mem_erase.1 hx).1),
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
        simp
      simp [herase]
    have e1 : (∑ a : Fin m, (Finset.univ.filter fun x => G.Adj x a).card)
        = ∑ a : Fin m, ∑ x : Fin m, (if G.Adj x a then 1 else 0) :=
      Finset.sum_congr rfl fun a _ => h1 a
    have e2 : (∑ a : Fin m, (Finset.univ.filter fun x => G.Adj x a).card)
        = ∑ a : Fin m, ∑ x : Fin m, (if G.Adj a x then 1 else 0) := by
      rw [e1]; exact hswap
    have htotal : (∑ a : Fin m, (Finset.univ.filter fun x => G.Adj x a).card)
        + (∑ a : Fin m, (Finset.univ.filter fun x => G.Adj x a).card)
        = ∑ _a : Fin m, (m - 1) := by
      nth_rewrite 2 [e2]
      rw [e1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hrow a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htotal
    have hsmul : m • (m - 1) = m * (m - 1) := by simp
    rw [hsmul] at htotal
    omega
  have hle : 3 * m ≤ ∑ a : Fin m,
      (Finset.univ.filter fun x => G.Adj x a).card := by
    calc 3 * m = ∑ _a : Fin m, 3 := by simp [Finset.sum_const, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun a _ => hindeg a
  have hmul : m * 6 ≤ m * (m - 1) := by
    have := hsum
    nlinarith [hle]
  have := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < m)
  omega

/--
It is easy to check that $f(1)=3$ and $f(2)=7$.

This is the statement for $f(2)$.
-/
theorem erdos_902.variants.f_two : f 2 = 7 := by
  refine le_antisymm (Nat.sInf_le seven_mem) ?_
  refine le_csInf ⟨7, seven_mem⟩ ?_
  rintro m ⟨hm, G, hG, hS⟩
  exact seven_le hm hG hS

end Erdos902

#print axioms Erdos902.erdos_902.variants.f_two
