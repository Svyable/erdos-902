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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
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

namespace Erdos902
open Finset
open scoped Classical

/-- Common dominators of a prescribed set. Loops are excluded by the tournament hypothesis. -/
noncomputable def witnesses {V : Type*} [Fintype V] (G : Digraph V) (E : Finset V) :=
  univ.filter fun x => ∀ e ∈ E, G.Adj x e

private theorem local_degree {V : Type*} (G : Digraph V) (hG : G.IsTournament)
    (D : Finset V) (hne : D.Nonempty) (r : ℕ)
    (hr : ∀ a ∈ D, r ≤ (D.filter fun x => G.Adj x a).card) :
    2*r+1 ≤ D.card := by
  let f (a x : V) : ℕ := if G.Adj x a then 1 else 0
  have low : D.card * r ≤ ∑ a ∈ D, ∑ x ∈ D, f a x := by
    calc
      _ = ∑ _a ∈ D, r := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have h := hr a ha
        rw [card_eq_sum_ones, sum_filter] at h
        exact h
  have rev : D.card * r ≤ ∑ a ∈ D, ∑ x ∈ D, f x a := by
    rw [sum_comm]
    exact low
  have both := Nat.add_le_add low rev
  rw [← sum_add_distrib] at both
  have row (a : V) (ha : a ∈ D) :
      (∑ x ∈ D, f a x) + (∑ x ∈ D, f x a) = D.card - 1 := by
    rw [← sum_add_distrib, ← sum_erase_add _ _ ha]
    have one (x : V) (hx : x ∈ D.erase a) : f a x + f x a = 1 := by
      have h := hG.2 x a (mem_erase.mp hx).1
      by_cases h' : G.Adj a x <;> simp [f,h,h']
    rw [sum_congr rfl one, sum_const, card_erase_of_mem ha]
    simp [f,hG.1]
  rw [sum_congr rfl row, sum_const, show D.card • (D.card - 1) = D.card * (D.card - 1) by simp,
    ← Nat.mul_add] at both
  have := Nat.le_of_mul_le_mul_left both (card_pos.mpr hne)
  have := card_pos.mpr hne
  omega

/-- If each n-set has at least t positive witnesses, every smaller set
has exponentially many. The induction stays inside its common dominators. -/
theorem witness_amplification {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsTournament) {n t : ℕ} (hn : n ≤ Fintype.card V) (ht : 0 < t)
    (h : ∀ F : Finset V, F.card = n → t ≤ (witnesses G F).card)
    (k : ℕ) (E : Finset V) (he : E.card + k = n) :
    (t+1) * 2^k ≤ (witnesses G E).card + 1 := by
  induction k generalizing E with
  | zero => simpa using Nat.add_le_add_right (h E (by omega)) 1
  | succ k ih =>
    obtain ⟨F,hEF,_,hF⟩ := exists_subsuperset_card_eq (subset_univ E)
      (show E.card ≤ n by omega) (by simpa using hn)
    have ne : (witnesses G E).Nonempty := by
      obtain ⟨x,hx⟩ := card_pos.mp (ht.trans_le (h F hF))
      exact ⟨x,mem_filter.mpr ⟨mem_univ _, fun e he' => (mem_filter.mp hx).2 e (hEF he')⟩⟩
    let r := (t+1) * 2^k
    have deg (a : V) (ha : a ∈ witnesses G E) :
        r-1 ≤ ((witnesses G E).filter fun x => G.Adj x a).card := by
      have out : a ∉ E := fun he' => hG.1 a ((mem_filter.mp ha).2 a he')
      have ind : r ≤ (witnesses G (insert a E)).card + 1 :=
        ih _ (by rw [card_insert_of_notMem out]; omega)
      have sub : witnesses G (insert a E) ⊆ (witnesses G E).filter fun x => G.Adj x a := by
        intro x hx
        have w := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e h' => w e (mem_insert_of_mem h')⟩,
          w a (mem_insert_self _ _)⟩
      have := card_le_card sub
      omega
    have := local_degree G hG _ ne _ deg
    rw [pow_succ, ← Nat.mul_assoc]
    change r * 2 ≤ _
    omega

/-- Erdős's lower bound for each nonvacuous tournament, independent of existence. -/
theorem tournament_lower {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsTournament) {n : ℕ} (hn : n ≤ Fintype.card V) (hs : HasPropertyS G n) :
    2^(n+1) - 1 ≤ Fintype.card V := by
  have h (F : Finset V) (hF : F.card = n) : 1 ≤ (witnesses G F).card := by
    obtain ⟨x,_,hx⟩ := hs F hF
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have bound := witness_amplification hG hn (by decide : 0 < 1) h n ∅ (by simp)
  simp only [witnesses, notMem_empty, false_implies, implies_true, filter_true, card_univ] at bound
  rw [pow_succ]
  omega

end Erdos902

#print axioms Erdos902.witness_amplification
#print axioms Erdos902.tournament_lower

namespace Erdos902
open Finset
open scoped Classical

/-- A finite construction by labels and lists. Each vertex names at most n labels.
A fresh label and the list of all target labels force all requested edges. -/
theorem tournament_exists (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n := by
  let L := Fin (n*n+1)
  let V := L × {s : Finset L // s.card ≤ n}
  let m := Fintype.card V
  let e : Fin m ≃ V := (Fintype.equivFin V).symm
  let label (x : Fin m) : L := (e x).1
  let names (x : Fin m) : Finset L := (e x).2.val
  let forced (x y : Fin m) : Prop := label y ∈ names x ∧ label x ∉ names y
  let G : Digraph (Fin m) := ⟨fun x y => forced x y ∨ (¬ forced y x ∧ x < y)⟩
  have loop (x : Fin m) : ¬ G.Adj x x := by
    change ¬ (forced x x ∨ (¬ forced x x ∧ x < x))
    simp [forced]
  refine ⟨m, ?_, G, ⟨loop, ?_⟩, ?_⟩
  · let emb (l : L) : V := (l, ⟨∅, by simp⟩)
    have hinj : Function.Injective emb := fun _ _ h => congrArg Prod.fst h
    have h := Fintype.card_le_of_injective emb hinj
    rw [show Fintype.card L = n*n+1 from Fintype.card_fin _] at h
    change n ≤ Fintype.card V
    exact le_trans (by nlinarith : n ≤ n*n+1) h
  · intro x y hxy
    change (forced x y ∨ (¬ forced y x ∧ x < y)) ↔
      ¬ (forced y x ∨ (¬ forced x y ∧ y < x))
    by_cases h : forced x y
    · have h' : ¬ forced y x := fun h' => h.2 h'.1
      simp [h,h']
    by_cases h' : forced y x
    · simp [h,h']
    rcases lt_or_gt_of_ne hxy with lt | gt
    · simp [h,h',lt,not_lt_of_ge lt.le]
    · simp [h,h',gt,not_lt_of_ge gt.le]
  · intro E hE
    have small : (E.biUnion names).card < (univ : Finset L).card := by
      calc
        _ ≤ ∑ y ∈ E, (names y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ E, n := sum_le_sum fun y _ => (e y).2.property
        _ = n*n := by simp [hE]
        _ < _ := by simp [L]
    obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card small
    let v : V := (l, ⟨E.image label, card_image_le.trans hE.le⟩)
    let x := e.symm v
    have ex : e x = v := e.apply_symm_apply v
    have beats (y : Fin m) (hy : y ∈ E) : G.Adj x y := by
      have hx : label x = l := congrArg Prod.fst ex
      have hn : names x = E.image label := congrArg (fun z : V => z.2.val) ex
      apply Or.inl
      unfold forced
      rw [hx, hn]
      exact ⟨mem_image_of_mem label hy, fun h => hl (mem_biUnion.mpr ⟨y,hy,h⟩)⟩
    exact ⟨x,fun hx => loop x (beats x hx),beats⟩

/-- Exact FC lower bound. The construction rules out the empty infimum. -/
theorem erdos_902.variants.erdos_lower (n : ℕ) : 2 ^ (n + 1) - 1 ≤ f n := by
  obtain ⟨m,hm,hG⟩ := tournament_exists n
  refine le_csInf ⟨m,hm,hG⟩ ?_
  rintro k ⟨hk,G,ht,hs⟩
  simpa using tournament_lower ht (by simpa using hk : n ≤ Fintype.card (Fin k)) hs

end Erdos902
#print axioms Erdos902.tournament_exists
#print axioms Erdos902.erdos_902.variants.erdos_lower
