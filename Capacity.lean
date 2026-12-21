import Solution
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# A local counting obstruction for tournaments with multiple dominators

Count incidences (A,y) where A is an n-subset of the common dominators
of E and y beats A. At least t vertices beat each A. Each y misses the t witnesses for E together with y. Members of the
pool also miss themselves, so the internal and external budgets differ.
-/
namespace Erdos902
open Finset
open scoped Classical

theorem witness_capacity {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsTournament) {n t : ℕ} (hn : n ≤ Fintype.card V)
    (h : ∀ F : Finset V, F.card = n → t ≤ (witnesses G F).card)
    (E : Finset V) (he : E.card < n) :
    (witnesses G E).card.choose n * t ≤
      (Fintype.card V - (witnesses G E).card) * (((witnesses G E).card - t).choose n) +
      (witnesses G E).card * (((witnesses G E).card - t - 1).choose n) := by
  let D := witnesses G E
  let pool := D.powersetCard n
  let row (A : Finset V) (y : V) : ℕ := if y ∈ witnesses G A then 1 else 0
  have lower (A : Finset V) (ha : A ∈ pool) : t ≤ ∑ y : V, row A y := by
    have b := h A (mem_powersetCard.mp ha).2
    unfold row
    rw [← sum_filter, ← card_eq_sum_ones]
    simpa using b
  let budget (y : V) := if y ∈ D then (D.card - t - 1).choose n else (D.card - t).choose n
  have upper (y : V) : (∑ A ∈ pool, row A y) ≤ budget y := by
    obtain ⟨F,hF,_,hf⟩ := exists_subsuperset_card_eq (subset_univ (insert y E))
      (show (insert y E).card ≤ n from (card_insert_le _ _).trans he) (by simpa using hn)
    have sub : witnesses G F ⊆ D := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,fun e h' => (mem_filter.mp hx).2 e (hF (mem_insert_of_mem h'))⟩
    have restrict : pool.filter (fun A => y ∈ witnesses G A) ⊆
        ((D \ witnesses G F).erase y).powersetCard n := by
      intro A ha
      obtain ⟨hA,hy⟩ := mem_filter.mp ha
      obtain ⟨hAD,hcard⟩ := mem_powersetCard.mp hA
      refine mem_powersetCard.mpr ⟨?_,hcard⟩
      intro x hx
      refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨hAD hx,?_⟩⟩
      · intro eq
        subst x
        exact hG.1 y ((mem_filter.mp hy).2 y hx)
      intro hw
      have hxy := (mem_filter.mp hw).2 y (hF (mem_insert_self _ _))
      have hne : x ≠ y := by
        intro eq
        rw [eq] at hxy
        exact hG.1 y hxy
      exact (hG.2 x y hne).mp hxy ((mem_filter.mp hy).2 x hx)
    have b := card_le_card restrict
    rw [card_powersetCard] at b
    unfold row
    rw [← sum_filter, ← card_eq_sum_ones]
    apply b.trans
    unfold budget
    have size := h F hf
    by_cases hy : y ∈ D
    · have hy' : y ∉ witnesses G F := fun hw =>
        hG.1 y ((mem_filter.mp hw).2 y (hF (mem_insert_self _ _)))
      rw [if_pos hy, card_erase_of_mem (mem_sdiff.mpr ⟨hy,hy'⟩), card_sdiff_of_subset sub]
      exact Nat.choose_le_choose n (by omega)
    · rw [if_neg hy, erase_eq_of_notMem (show y ∉ D \ witnesses G F from fun hx => hy (mem_sdiff.mp hx).1),
        card_sdiff_of_subset sub]
      exact Nat.choose_le_choose n (by omega)
  have low := sum_le_sum lower
  rw [sum_const, sum_comm] at low
  have b := low.trans (sum_le_sum (s := univ) (fun y _ => upper y))
  rw [← sum_sdiff (subset_univ D)] at b
  have outside : (∑ y ∈ univ \ D, budget y) =
      (Fintype.card V - D.card) * (D.card-t).choose n := by
    rw [sum_congr rfl (fun y hy => show budget y = (D.card-t).choose n from
      if_neg (mem_sdiff.mp (show y ∈ univ \ D from hy)).2), sum_const, card_sdiff_of_subset (subset_univ D), card_univ]
    simp
  have inside : (∑ y ∈ D, budget y) = D.card * (D.card-t-1).choose n := by
    rw [sum_congr rfl (fun y hy => show budget y = (D.card-t-1).choose n from
      if_pos hy), sum_const]
    simp
  rw [outside,inside] at b
  simpa [pool, D, card_powersetCard] using b

end Erdos902
#print axioms Erdos902.witness_capacity
