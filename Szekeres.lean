import Solution
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Szekeres and Szekeres (1965), with multiplicity
We use the finite construction and the witness amplification theorem in Solution.
The asymptotic statement follows Formal Conjectures, Erdős problem 902 (Apache-2.0).
-/

open Finset Filter
open scoped Classical
namespace Erdos902

/-- A set one short of full size has at least n+t common dominators.
Choose up to n of them, then beat those chosen vertices with y.
The t witnesses for the original set extended by y must be fresh. -/
theorem fresh_witnesses {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsTournament) {n t : ℕ} (hn : n ≤ Fintype.card V) (ht : 0 < t)
    (h : ∀ F : Finset V, F.card = n → t ≤ (witnesses G F).card)
    (E : Finset V) (he : E.card < n) :
    n+t ≤ (witnesses G E).card := by
  let D := witnesses G E
  obtain ⟨A,hAD,hA⟩ := exists_subset_card_eq (s := D) (min_le_right n D.card)
  have extend (S : Finset V) (hs : S.card ≤ n) : t ≤ (witnesses G S).card := by
    obtain ⟨F,hSF,_,hF⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simpa using hn)
    apply (h F hF).trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun e he' => (mem_filter.mp hx).2 e (hSF he')⟩
  obtain ⟨y,hy⟩ := card_pos.mp (ht.trans_le (extend A (hA.le.trans (min_le_left _ _))))
  have sub : witnesses G (insert y E) ⊆ D \ A := by
    intro x hx
    have w := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e h' => w e (mem_insert_of_mem h')⟩,?_⟩
    intro ha
    have hxy := w y (mem_insert_self _ _)
    have hne : x ≠ y := by
      intro eq
      rw [eq] at hxy
      exact hG.1 y hxy
    exact (hG.2 x y hne).mp hxy ((mem_filter.mp hy).2 x ha)
  have hi : (insert y E).card ≤ n := (card_insert_le _ _).trans he
  have left := (extend _ hi).trans (card_le_card sub)
  rw [card_sdiff_of_subset hAD,hA] at left
  change n+t ≤ D.card
  omega

theorem szekeres_multiplicity {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsTournament) {n t : ℕ} (hn : n+1 ≤ Fintype.card V) (ht : 0 < t)
    (h : ∀ F : Finset V, F.card = n+1 → t ≤ (witnesses G F).card) :
    (n+1+t+1) * 2^n ≤ Fintype.card V + 1 := by
  have step (E : Finset V) (he : E.card = n) : n+1+t ≤ (witnesses G E).card :=
    fresh_witnesses hG hn ht h E (by omega)
  have bound := witness_amplification hG (by omega : n ≤ Fintype.card V)
    (by omega : 0 < n+1+t) step n ∅ (by simp)
  simpa [witnesses] using bound

private theorem one_witness {V : Type*} [Fintype V] {G : Digraph V}
    {n : ℕ} (hs : HasPropertyS G n) (F : Finset V) (hF : F.card = n) :
    1 ≤ (witnesses G F).card := by
  obtain ⟨x,_,hx⟩ := hs F hF
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

theorem szekeres_finite (n : ℕ) : (n+3) * 2^n - 1 ≤ f (n+1) := by
  obtain ⟨m,hm,hG⟩ := tournament_exists (n+1)
  refine le_csInf ⟨m,hm,hG⟩ ?_
  rintro k ⟨hk,G,ht,hs⟩
  have b := szekeres_multiplicity ht (by simpa using hk : n+1 ≤ Fintype.card (Fin k))
    (by decide : 0 < 1) (one_witness hs)
  rw [Fintype.card_fin] at b
  change (n+3) * 2^n ≤ k + 1 at b
  omega

theorem erdos_902.variants.szekeres_lower :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * n * 2 ^ n ≤ (f n : ℝ) := by
  refine ⟨1/2, by norm_num, eventually_atTop.2 ⟨1, ?_⟩⟩
  rintro (_ | n) hn
  · omega
  have b : (n+1) * 2^n ≤ f (n+1) := by
    have h := szekeres_finite n
    have hp : 0 < 2^n := by positivity
    rw [Nat.add_mul] at h ⊢
    omega
  have cast : ((n : ℝ)+1) * 2^n ≤ (f (n+1) : ℝ) := by exact_mod_cast b
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  linarith

end Erdos902
#print axioms Erdos902.fresh_witnesses
#print axioms Erdos902.szekeres_multiplicity
#print axioms Erdos902.szekeres_finite
#print axioms Erdos902.erdos_902.variants.szekeres_lower

namespace Erdos902

/-- Quadratic residues modulo 19, excluding zero. -/
private def hit (x : Fin 19) : Bool :=
  decide (x ∈ ({1,4,5,6,7,9,11,16,17} : Finset (Fin 19)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cover19 : ∀ b c : Fin 19, ∃ z : Fin 19,
    hit (0-z) = true ∧ hit (b-z) = true ∧ hit (c-z) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Paley's tournament. Translation reduces the check to two offsets. -/
theorem nineteen_mem : 3 ≤ 19 ∧ ∃ G : Digraph (Fin 19),
    G.IsTournament ∧ HasPropertyS G 3 := by
  have ht : (∀ x : Fin 19, ¬ hit (x-x) = true) ∧
      (∀ x y : Fin 19, x ≠ y → (hit (y-x) = true ↔ ¬ hit (x-y) = true)) := by
    decide +kernel
  refine ⟨by decide, ⟨fun x y => hit (y-x) = true⟩, ht, ?_⟩
  intro E hE
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp hE
  obtain ⟨z,h0,hb,hc⟩ := cover19 (b-a) (c-a)
  have beats (y : Fin 19) (hy : y ∈ ({a,b,c} : Finset (Fin 19))) :
      hit (y-(z+a)) = true := by
    rw [show y-(z+a) = y-a-z by abel]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rwa [sub_self]
    · exact hb
    · exact hc
  exact ⟨z+a, fun hx => ht.1 _ (beats _ hx), beats⟩

theorem erdos_902.variants.szekeres_f_three : f 3 = 19 := by
  exact le_antisymm (Nat.sInf_le nineteen_mem) (szekeres_finite 2)

end Erdos902
#print axioms Erdos902.nineteen_mem
#print axioms Erdos902.erdos_902.variants.szekeres_f_three
