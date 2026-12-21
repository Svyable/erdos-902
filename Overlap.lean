import Pool
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! The two simultaneous counts on p. 3 of Zeel Patel's Two counts
for Schütte's tournament problem (15 December 2026), before taking
logarithms. Both inequalities refer to the same finite class E. -/
namespace Erdos902
open Finset
open scoped Classical

private lemma fibers {α β : Type*} [DecidableEq β] (E : Finset α) (f : α → β) {a b : ℕ}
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
      change (U \ Q).card = n-u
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

private lemma select_class {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (ht : T.Nonempty) (h : ∀ x ∈ S, f x ∈ T) :
    ∃ y, S.card ≤ T.card * (S.filter fun x => f x = y).card := by
  obtain ⟨y,_,hy⟩ := exists_max_image T (fun y => (S.filter fun x => f x = y).card) ht
  refine ⟨y, ?_⟩
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) h]
  exact (sum_le_sum hy).trans (by simp)

set_option maxHeartbeats 1200000 in
/-- Select a common class for both counts with polynomial loss. -/
theorem select_overlap (R : Finset V) (H : Finset V → Finset V) (n : ℕ)
    (pool : ∀ U ⊆ R, U.card = n → H U ⊆ R ∧ U ⊆ R \ H U)
    (hn : n ≤ R.card) (minsize : ∀ U ⊆ R, U.card = n → n ≤ (H U).card) :
    ∃ y z t u : ℕ, ∃ E : Finset (Finset V × Finset V),
      n ≤ y ∧ R.card.choose n * y.choose n ≤ (R.card+1)^4 * E.card ∧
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
  refine ⟨y,z,t,u,E,?_,?_,?_⟩
  · rw [card_powersetCard] at hy
    have pos : 0 < S.card := by
      have h := (Nat.choose_pos hn).trans_le hy
      change 0 < T.card * S.card at h
      by_contra! he
      rw [show S.card = 0 by omega,mul_zero] at h
      omega
    obtain ⟨U,hU⟩ := card_pos.mp pos
    obtain ⟨hu,e⟩ := mem_filter.mp hU
    rw [← e]
    exact minsize U (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hu).2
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

set_option maxHeartbeats 1600000 in
/-- Simultaneous finite bounds using actual common predecessors. The
intersection t and marked count u are shared by both inequalities. -/
theorem tournament_overlap_feasible [Fintype V] {G : Digraph V} (ht : G.IsTournament)
    {n b c : ℕ} (hn : 0 < n) (prop : HasPropertyS G n) (S : Finset V)
    (hr : n ≤ (witnesses G S).card) (hb : n ≤ b)
    (B : Level G (S.card+1) b) (C : Level G (S.card+2) c) :
    let r := (witnesses G S).card
    ∃ y z t u w : ℕ, b ≤ y ∧ b ≤ z ∧ c ≤ t ∧ y ≤ r ∧ z ≤ r ∧ t ≤ z ∧ u ≤ n ∧ z-t ≤ r-y ∧ 0 < w ∧
      r.choose n * y.choose n ≤ (r+1)^4 * w ∧
      w ≤ Fintype.card V * ((z.choose u * (r-z).choose (n-u)) * (y-t).choose n) ∧
      w ≤ Fintype.card V * (y.choose n * ((z-t).choose u * (r-y-(z-t)).choose (n-u))) := by
  intro Rsize
  let R := witnesses G S
  obtain ⟨v,_⟩ := card_pos.mp (hn.trans_le hr)
  have pick (U : Finset V) : ∃ a : V, U.card = n → ∀ x ∈ U, G.Adj a x := by
    by_cases e : U.card = n
    · obtain ⟨a,_,ha⟩ := prop U e
      exact ⟨a,fun _ => ha⟩
    exact ⟨v,fun h => False.elim (e h)⟩
  choose a ha using pick
  let K (x : V) := witnesses G (insert x S)
  let H (U : Finset V) := K (a U)
  have out (U : Finset V) (sub : U ⊆ R) (sz : U.card = n) : a U ∉ S := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
    intro h
    have e := (mem_filter.mp (sub hx)).2 _ h
    have ne : x ≠ a U := by
      intro he
      rw [← he] at e
      exact ht.1 _ e
    exact (ht.2 _ _ ne).mp e (ha U sz x hx)
  have big (U : Finset V) (sub : U ⊆ R) (sz : U.card = n) : b ≤ (H U).card :=
    B _ (card_insert_of_notMem (out U sub sz))
  have pool (U : Finset V) (sub : U ⊆ R) (sz : U.card = n) :
      H U ⊆ R ∧ U ⊆ R \ H U := by
    constructor
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,fun i hi =>
        (mem_filter.mp hx).2 i (mem_insert_of_mem hi)⟩
    · intro x hx
      refine mem_sdiff.mpr ⟨sub hx,fun h => ?_⟩
      have ne : a U ≠ x := by
        intro e
        have w := ha U sz x hx
        rw [e] at w
        exact ht.1 _ w
      exact (ht.2 _ _ ne).mp (ha U sz x hx) ((mem_filter.mp h).2 _ (mem_insert_self _ _))
  obtain ⟨y,z,t,u,E,hy,low,rows⟩ := select_overlap R H n pool hr
    (fun U sub sz => hb.trans (big U sub sz))
  have pos : 0 < E.card := by
    have h := (Nat.mul_pos (Nat.choose_pos hr) (Nat.choose_pos hy)).trans_le low
    by_contra! he
    rw [show E.card = 0 by omega, mul_zero] at h
    omega
  obtain ⟨⟨U,W⟩,mem⟩ := card_pos.mp pos
  have p := rows _ mem
  have sub : W ⊆ R := fun x hx => p.first (mem_sdiff.mp (p.right hx)).1
  have diff : a W ≠ a U := by
    obtain ⟨x,hx⟩ := card_pos.mp (hn.trans_eq p.sizeV.symm)
    obtain ⟨yes,no⟩ := mem_sdiff.mp (p.right hx)
    intro e
    apply no
    change x ∈ K (a W)
    rw [e]
    exact yes
  have two := C (insert (a W) (insert (a U) S)) (by
    rw [card_insert_of_notMem (show a W ∉ insert (a U) S by
      simp [diff,out W sub p.sizeV]),card_insert_of_notMem (out U p.left p.sizeU)])
  have both : witnesses G (insert (a W) (insert (a U) S)) ⊆ H U ∩ H W := by
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i hi => h i (mem_insert_of_mem hi)⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => h i (insert_subset_insert (a W) (subset_insert (a U) S) hi)⟩⟩
  have cap (f : Finset V × Finset V → Finset V) :
      (E.image fun p => H (f p)).card ≤ Fintype.card V := by
    have sub' : (E.image fun p => H (f p)) ⊆ univ.image K := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨a (f q),mem_univ _,rfl⟩
    exact (card_le_card sub').trans (card_image_le.trans (card_le_univ _))
  have feasible : z-t ≤ Rsize-y := by
    have union : H U ∪ H W ⊆ R := union_subset p.first p.second
    have l : (H U ∪ H W).card ≤ Rsize := card_le_card union
    have e := card_union_add_card_inter (H U) (H W)
    have h₁ : (H U).card = y := p.sizeP
    have h₂ : (H W).card = z := p.sizeQ
    have h₃ : (H U ∩ H W).card = t := p.both
    omega
  exact ⟨y,z,t,u,E.card,(big U p.left p.sizeU).trans_eq p.sizeP,
    (big W sub p.sizeV).trans_eq p.sizeQ,(two.trans (card_le_card both)).trans_eq p.both,
    p.sizeP.symm.trans_le (card_le_card p.first),
    p.sizeQ.symm.trans_le (card_le_card p.second),
    p.both.symm.trans_le ((card_le_card (show H U ∩ H W ⊆ H W from inter_subset_right)).trans_eq p.sizeQ),
    p.marked.symm.trans_le ((card_le_card (show U ∩ H W ⊆ U from inter_subset_left)).trans_eq p.sizeU),
    feasible,pos,low,simultaneous_counts R H E rows (cap Prod.fst) (cap Prod.snd)⟩

theorem tournament_overlap [Fintype V] {G : Digraph V} (ht : G.IsTournament)
    {n b c : ℕ} (hn : 0 < n) (prop : HasPropertyS G n) (S : Finset V)
    (hr : n ≤ (witnesses G S).card) (hb : n ≤ b)
    (B : Level G (S.card+1) b) (C : Level G (S.card+2) c) :
    let r := (witnesses G S).card
    ∃ y z t u w : ℕ, b ≤ y ∧ b ≤ z ∧ c ≤ t ∧ y ≤ r ∧ z ≤ r ∧ t ≤ z ∧ 0 < w ∧
      r.choose n * y.choose n ≤ (r+1)^4 * w ∧
      w ≤ Fintype.card V * ((z.choose u * (r-z).choose (n-u)) * (y-t).choose n) ∧
      w ≤ Fintype.card V * (y.choose n * ((z-t).choose u * (r-y-(z-t)).choose (n-u))) := by
  obtain ⟨y,z,t,u,w,h₁,h₂,h₃,h₄,h₅,h₆,_,_,rest⟩ :=
    tournament_overlap_feasible ht hn prop S hr hb B C
  exact ⟨y,z,t,u,w,h₁,h₂,h₃,h₄,h₅,h₆,rest⟩

end Erdos902
#print axioms Erdos902.tournament_overlap_feasible
#print axioms Erdos902.simultaneous_counts
#print axioms Erdos902.select_overlap
#print axioms Erdos902.tournament_overlap
