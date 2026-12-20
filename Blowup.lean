import Pool
import Mathlib.Data.Fintype.Prod

/-! A construction in the opposite direction. A common predecessor in the base
tournament provides one whole fiber of predecessors in a lexicographic blow-up. -/

namespace Erdos902
open Finset
open scoped Classical

private theorem witness_of_beats {V : Type*} [Fintype V] {G : Digraph V}
    {E : Finset V} {x : V} (h : ∀ y ∈ E, G.Adj x y) : x ∈ witnesses G E :=
  mem_filter.mpr ⟨mem_univ _,h⟩

private theorem blowup {V : Type*} [Fintype V] {G : Digraph V}
    (ht : G.IsTournament) {n : ℕ} (hn : n ≤ Fintype.card V)
    (hs : HasPropertyS G n) (t : ℕ) :
    ∃ H : Digraph (V × Fin t), H.IsTournament ∧ Level H n t := by
  let H : Digraph (V × Fin t) := ⟨fun a b =>
    G.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)⟩
  refine ⟨H, ⟨?_, ?_⟩, ?_⟩
  · intro a
    change ¬ (G.Adj a.1 a.1 ∨ (a.1 = a.1 ∧ a.2 < a.2))
    simp [ht.1]
  · rintro ⟨x,i⟩ ⟨y,j⟩ ne
    change (G.Adj x y ∨ (x = y ∧ i < j)) ↔ ¬ (G.Adj y x ∨ (y = x ∧ j < i))
    by_cases eq : x = y
    · subst y
      have nij : i ≠ j := fun e => ne (by rw [e])
      simp only [ht.1, false_or, true_and]
      exact ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (le_of_not_gt h) nij⟩
    · simpa only [eq,Ne.symm eq,false_and,or_false] using ht.2 x y eq
  · intro E he
    obtain ⟨F,hF,_,hf⟩ := exists_subsuperset_card_eq (subset_univ (E.image Prod.fst))
      (card_image_le.trans he.le) (by simpa using hn)
    obtain ⟨x,_,hx⟩ := hs F hf
    let emb : Fin t ↪ V × Fin t := ⟨fun i => (x,i),fun _ _ e => congrArg Prod.snd e⟩
    have sub : univ.map emb ⊆ witnesses H E := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      apply witness_of_beats
      intro y hy
      exact Or.inl (hx _ (hF (mem_image_of_mem Prod.fst hy)))
    simpa using card_le_card sub

/-- Realize multiplicity t on precisely t times the minimum single-witness order. -/
theorem multiplicity_construction (n t : ℕ) (pos : 0 < t) :
    n ≤ Fintype.card (Fin (f n) × Fin t) ∧
    Fintype.card (Fin (f n) × Fin t) = f n * t ∧
    ∃ H : Digraph (Fin (f n) × Fin t), H.IsTournament ∧ Level H n t := by
  let S := {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}
  obtain ⟨m,hm⟩ := tournament_exists n
  have nonempty : S.Nonempty := ⟨m,hm⟩
  have least : f n ∈ S := Nat.sInf_mem nonempty
  obtain ⟨hn,G,ht,hs⟩ := least
  have size : Fintype.card (Fin (f n) × Fin t) = f n * t := by simp
  refine ⟨?_,size,blowup ht (by simpa using hn) hs t⟩
  rw [size]
  exact hn.trans (Nat.le_mul_of_pos_right _ pos)

end Erdos902
#print axioms Erdos902.multiplicity_construction
