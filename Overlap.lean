import Pool
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-! The two simultaneous counts on p. 3 of Zeel Patel's Two counts
for Schütte's tournament problem (15 December 2026), before taking
logarithms. Both inequalities refer to the same finite class E. -/
namespace Erdos902
open Finset
open scoped Classical

private lemma fibers {α β : Type*} (E : Finset α) (f : α → β) {a b : ℕ}
    (sizes : (E.image f).card ≤ a)
    (row : ∀ x ∈ E, (E.filter fun y => f y = f x).card ≤ b) :
    E.card ≤ a*b := by
  rw [card_eq_sum_card_image f E]
  refine le_trans (sum_le_sum (g := fun _ => b) ?_) ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact row x hx
  · simpa using Nat.mul_le_mul_right b sizes

variable {V : Type*}

private lemma split_count (E : Finset (Finset V)) (R Q : Finset V) (n u : ℕ)
    (sub : Q ⊆ R)
    (rows : ∀ U ∈ E, U ⊆ R ∧ U.card = n ∧ (U ∩ Q).card = u) :
    E.card ≤ Q.card.choose u * (R.card-Q.card).choose (n-u) := by
  let T := Q.powersetCard u ×ˢ (R \ Q).powersetCard (n-u)
  have b : E.card ≤ T.card := by
    apply card_le_card_of_injOn (fun U => (U ∩ Q, U \ Q))
    · intro U hU
      obtain ⟨hu,hn,he⟩ := rows U hU
      apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
        mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
          ⟨hu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,?_⟩⟩
      have := card_sdiff_add_card_inter U Q
      omega
    · intro U _ W _ h
      have e := congrArg (fun p : Finset V × Finset V => p.2 ∪ p.1) h
      simpa only [sdiff_union_inter] using e
  simpa only [T,card_product,card_powersetCard,card_sdiff_of_subset sub] using b

/-- A class with fixed first and second pool sizes, overlap, and marked
intersection. H is the deterministic pool selected by a set of opponents. -/
structure OverlapRow (R : Finset V) (H : Finset V → Finset V)
    (n y z t u : ℕ) (p : Finset V × Finset V) : Prop where
  left : p.1 ⊆ R
  first : H p.1 ⊆ R
  second : H p.2 ⊆ R
  avoid : p.1 ⊆ R \ H p.1
  right : p.2 ⊆ H p.1 \ H p.2
  sizeU : p.1.card = n
  sizeV : p.2.card = n
  sizeP : (H p.1).card = y
  sizeQ : (H p.2).card = z
  both : (H p.1 ∩ H p.2).card = t
  marked : (p.1 ∩ H p.2).card = u

set_option maxHeartbeats 1200000 in
theorem simultaneous_counts (R : Finset V) (H : Finset V → Finset V)
    (E : Finset (Finset V × Finset V)) {n y z t u N : ℕ}
    (rows : ∀ p ∈ E, OverlapRow R H n y z t u p)
    (first : (E.image fun p => H p.1).card ≤ N)
    (second : (E.image fun p => H p.2).card ≤ N) :
    E.card ≤ N * ((z.choose u * (R.card-z).choose (n-u)) * (y-t).choose n) ∧
    E.card ≤ N * (y.choose n * ((z-t).choose u * (R.card-y-(z-t)).choose (n-u))) := by
  constructor
  · apply fibers E (fun p => H p.2) second
    intro p hp
    let A := E.filter fun q => H q.2 = H p.2
    have P := rows p hp
    apply fibers A Prod.fst
    · rw [← P.sizeQ]
      apply split_count _ R _ _ _ P.second
      intro U hU
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hU
      obtain ⟨h,e⟩ := mem_filter.mp hq
      have Q := rows q h
      exact ⟨Q.left,Q.sizeU,by rw [← e]; exact Q.marked⟩
    · intro q hq
      have Q := rows q (mem_filter.mp hq).1
      have size : (H q.1 \ H q.2).card = y-t := by
        have := card_sdiff_add_card_inter (H q.1) (H q.2)
        rw [Q.both,Q.sizeP] at this
        omega
      rw [← size, ← card_powersetCard]
      apply card_le_card_of_injOn Prod.snd
      · intro w hw
        obtain ⟨ha,ew⟩ := mem_filter.mp hw
        obtain ⟨h,e⟩ := mem_filter.mp ha
        have W := rows w h
        refine mem_powersetCard.mpr ⟨?_,W.sizeV⟩
        rw [← ew, (mem_filter.mp hq).2, ← e]
        exact W.right
      · intro w hw v hv eq
        exact Prod.ext ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm) eq
  · apply fibers E (fun p => H p.1) first
    intro p hp
    let A := E.filter fun q => H q.1 = H p.1
    have P := rows p hp
    apply fibers A Prod.snd
    · rw [← P.sizeP, ← card_powersetCard]
      apply card_le_card
      intro U hU
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hU
      obtain ⟨h,e⟩ := mem_filter.mp hq
      have Q := rows q h
      rw [← e]
      exact mem_powersetCard.mpr ⟨fun x hx => (mem_sdiff.mp (Q.right hx)).1,Q.sizeV⟩
    · intro q hq
      have Q := rows q (mem_filter.mp hq).1
      let B := A.filter fun w => w.2 = q.2
      have size : (H q.2 \ H q.1).card = z-t := by
        have := card_sdiff_add_card_inter (H q.2) (H q.1)
        rw [inter_comm,Q.both,Q.sizeQ] at this
        omega
      have sub : H q.2 \ H q.1 ⊆ R \ H q.1 := fun x hx =>
        mem_sdiff.mpr ⟨Q.second (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      have bound := split_count (B.image Prod.fst) _ _ n u sub
      rw [size,card_sdiff_of_subset Q.first,Q.sizeP] at bound
      have inj : (B : Set (Finset V × Finset V)).InjOn Prod.fst := by
        intro w hw v hv eq
        exact Prod.ext eq ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
      change B.card ≤ _
      rw [← card_image_of_injOn inj]
      apply bound
      intro U hU
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hU
      obtain ⟨ha,ew⟩ := mem_filter.mp hw
      obtain ⟨h,e⟩ := mem_filter.mp ha
      have W := rows w h
      have eq := e.trans (mem_filter.mp hq).2.symm
      rw [← eq, ← ew]
      refine ⟨W.avoid,W.sizeU,?_⟩
      have same : w.1 ∩ (H w.2 \ H w.1) = w.1 ∩ H w.2 := by
        ext x
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,(mem_sdiff.mp (W.avoid a.1)).2⟩⟩
      rw [same,W.marked]

private lemma select_class {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → β) (ht : T.Nonempty) (h : ∀ x ∈ S, f x ∈ T) :
    ∃ y, S.card ≤ T.card * (S.filter fun x => f x = y).card := by
  obtain ⟨y,_,hy⟩ := exists_max_image T (fun y => (S.filter fun x => f x = y).card) ht
  refine ⟨y, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) h]
  exact (sum_le_sum hy).trans (by simp)

set_option maxHeartbeats 1200000 in
/-- Select a common class for both counts with polynomial loss. -/
theorem select_overlap (R : Finset V) (H : Finset V → Finset V) (n : ℕ)
    (pool : ∀ U ⊆ R, U.card = n → H U ⊆ R ∧ U ⊆ R \ H U) :
    ∃ y z t u (E : Finset (Finset V × Finset V)),
      R.card.choose n * y.choose n ≤ (R.card+1)^4 * E.card ∧
      ∀ p ∈ E, OverlapRow R H n y z t u p := by
  let T := range (R.card+1)
  have ht : T.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  have small {A : Finset V} (h : A ⊆ R) : A.card ∈ T :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card h))
  obtain ⟨y,hy⟩ := select_class (R.powersetCard n) T (fun U => (H U).card) ht
    (fun U hu => small (pool U (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hu).2).1)
  let S := (R.powersetCard n).filter fun U => (H U).card = y
  let row (U : Finset V) := ({U} : Finset (Finset V)) ×ˢ (H U).powersetCard n
  let D := S.biUnion row
  have eq : D.card = S.card * y.choose n := by
    have dis : (S : Set (Finset V)).PairwiseDisjoint row := by
      intro U _ W _ ne
      apply disjoint_left.mpr
      intro p hp hq
      exact ne ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
        (mem_singleton.mp (mem_product.mp hq).1))
    unfold D
    rw [card_biUnion dis]
    calc
      _ = ∑ _U ∈ S, y.choose n := by
        apply sum_congr rfl
        intro U hU
        simp only [row,card_product,card_singleton,one_mul,card_powersetCard,(mem_filter.mp hU).2]
      _ = _ := by simp
  have basic (p : Finset V × Finset V) (hp : p ∈ D) :
      p.1 ∈ S ∧ p.2 ⊆ H p.1 ∧ p.2.card = n := by
    obtain ⟨U,hu,hp⟩ := mem_biUnion.mp hp
    obtain ⟨he,hv⟩ := mem_product.mp hp
    rw [← mem_singleton.mp he] at hu hv
    exact ⟨hu,mem_powersetCard.mp hv⟩
  let label (p : Finset V × Finset V) :=
    ((H p.2).card,(H p.1 ∩ H p.2).card,(p.1 ∩ H p.2).card)
  have maps (p) (hp : p ∈ D) : label p ∈ T ×ˢ (T ×ˢ T) := by
    obtain ⟨hu,hv,hn⟩ := basic p hp
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
    have q := (pool _ (hv.trans (pool _ sub sz).1) hn).1
    exact mem_product.mpr ⟨small q,mem_product.mpr
      ⟨small (inter_subset_right.trans q),small (inter_subset_right.trans q)⟩⟩
  obtain ⟨⟨z,t,u⟩,hz⟩ := select_class D _ label (ht.product (ht.product ht)) maps
  let E := D.filter fun p => label p = (z,t,u)
  refine ⟨y,z,t,u,E,?_,?_⟩
  · rw [card_powersetCard] at hy
    rw [card_product,card_product] at hz
    change D.card ≤ T.card * (T.card*T.card) * E.card at hz
    calc
      _ ≤ (T.card*S.card)*y.choose n := Nat.mul_le_mul_right _ hy
      _ = T.card*D.card := by rw [eq,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hz
      _ = _ := by rw [show T.card = R.card+1 from card_range _]; ring
  · intro p hp
    obtain ⟨hd,he⟩ := mem_filter.mp hp
    obtain ⟨hu,hv,hn⟩ := basic p hd
    obtain ⟨ha,hy'⟩ := mem_filter.mp hu
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
    obtain ⟨hP,av⟩ := pool _ sub sz
    obtain ⟨hQ,aw⟩ := pool _ (hv.trans hP) hn
    simp only [label,Prod.mk.injEq] at he
    exact ⟨sub,hP,hQ,av,fun x hx => mem_sdiff.mpr ⟨hv hx,(mem_sdiff.mp (aw hx)).2⟩,
      sz,hn,hy',he.1,he.2.1,he.2.2⟩

end Erdos902
#print axioms Erdos902.simultaneous_counts
#print axioms Erdos902.select_overlap
