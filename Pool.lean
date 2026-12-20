import Solution

/-!
# Integer extension bounds inside a common neighborhood

Based on the cross-level argument of Vittal Mukunda, *Improved lower bounds
for Schütte's tournament problem*, §3. Instead of counting whole subsets
at once we extend one point at a time, retaining integrality at each step.
-/

namespace Erdos902
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : Digraph V}

/-- A lower bound at a fixed level of the tournament. -/
def Level (G : Digraph V) (s h : ℕ) : Prop :=
  ∀ A : Finset V, A.card = s → h ≤ (witnesses G A).card

/-- Local counts exclude the original set A throughout, even at level zero. -/
def LocalCount (G : Digraph V) (A : Finset V) (j r : ℕ) : Prop :=
  ∀ U ⊆ witnesses G A, U.card = j → r ≤ (witnesses G U \ A).card

private lemma outside (ht : G.IsTournament) {A : Finset V} {x : V}
    (hx : x ∈ witnesses G A) : x ∉ A :=
  fun ha => ht.1 x ((mem_filter.mp hx).2 x ha)

omit [Fintype V] in
private lemma asymm_adj (ht : G.IsTournament) {x y : V} (h : G.Adj x y) : ¬ G.Adj y x := by
  have ne : x ≠ y := by
    intro he
    rw [he] at h
    exact ht.1 y h
  exact (ht.2 x y ne).mp h

lemma Level.localCount (ht : G.IsTournament) {j r : ℕ}
    (H : Level G j r) (hj : 0 < j) (A : Finset V) : LocalCount G A j r := by
  intro U sub hu
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  apply (H U hu).trans
  apply card_le_card
  intro y hy
  exact mem_sdiff.mpr ⟨hy,fun ha =>
    asymm_adj ht ((mem_filter.mp hy).2 x hx) ((mem_filter.mp (sub hx)).2 y ha)⟩

/-- Count extensions of U by elements of R ∖ U, where R = D(A).
Each candidate misses h extensions, and candidates in R also miss themselves. -/
theorem extension_count (ht : G.IsTournament) {s h j r : ℕ}
    (H : Level G (s+1) h) {A : Finset V} (ha : A.card = s)
    (next : LocalCount G A (j+1) r)
    {U : Finset V} (sub : U ⊆ witnesses G A) (hu : U.card = j) :
    ((witnesses G A).card - j) * r +
      ((witnesses G U \ A) ∩ witnesses G A).card ≤
    ((witnesses G A).card - j - h) * (witnesses G U \ A).card := by
  let R := witnesses G A
  let X := R \ U
  let C := witnesses G U \ A
  let hit (x y : V) : ℕ := if G.Adj y x then 1 else 0
  have lower (x : V) (hx : x ∈ X) : r ≤ ∑ y ∈ C, hit x y := by
    obtain ⟨hr,ho⟩ := mem_sdiff.mp hx
    have b := next (insert x U) (insert_subset hr sub) (by rw [card_insert_of_notMem ho,hu])
    unfold hit
    rw [← sum_filter, ← card_eq_sum_ones]
    apply b.trans
    apply card_le_card
    intro y hy
    obtain ⟨hw,hyA⟩ := mem_sdiff.mp hy
    have w := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      fun z hz => w z (mem_insert_of_mem hz)⟩,hyA⟩,w x (mem_insert_self _ _)⟩
  have upper (y : V) (hy : y ∈ C) :
      (∑ x ∈ X, hit x y) + (if y ∈ R then 1 else 0) ≤ X.card - h := by
    obtain ⟨hw,hyA⟩ := mem_sdiff.mp hy
    let B := witnesses G (insert y A)
    let T := X.filter fun x => G.Adj y x
    have hb : h ≤ B.card := H _ (by rw [card_insert_of_notMem hyA, ha])
    have missed : B ⊆ X \ T := by
      intro x hx
      have w := (mem_filter.mp hx).2
      have neg := asymm_adj ht (w y (mem_insert_self _ _))
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        fun z hz => w z (mem_insert_of_mem hz)⟩,fun hxU => neg ((mem_filter.mp hw).2 x hxU)⟩,
        fun hT => neg (mem_filter.mp hT).2⟩
    have diff : (X \ T).card = X.card - T.card := card_sdiff_of_subset (filter_subset _ _)
    have ts : T.card ≤ X.card := card_le_card (filter_subset _ _)
    unfold hit
    rw [← sum_filter, ← card_eq_sum_ones]
    change T.card + _ ≤ _
    by_cases hyr : y ∈ R
    · rw [if_pos hyr]
      have ym : y ∈ X \ T := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyr,outside ht hw⟩,
        fun hyT => ht.1 y (mem_filter.mp hyT).2⟩
      have b := card_le_card (insert_subset ym missed)
      have out : y ∉ B := fun hB => outside ht hB (mem_insert_self _ _)
      rw [card_insert_of_notMem out] at b
      omega
    · rw [if_neg hyr]
      have := card_le_card missed
      omega
  have lo := sum_le_sum lower
  have hi := sum_le_sum upper
  rw [sum_const, sum_comm] at lo
  rw [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones, sum_const] at hi
  have eq : (C.filter fun y => y ∈ R) = C ∩ R := by ext; simp
  rw [eq] at hi
  have b := Nat.add_le_add_right lo (C ∩ R).card
  have size : X.card = R.card - j := (card_sdiff_of_subset sub).trans (by rw [hu])
  have all := b.trans hi
  simp only [size] at all
  simpa [R,C,Nat.mul_comm] using all


/-- Extra misses among internal witnesses. -/
def bonus (j p h : ℕ) := if j = 0 then p else if j = 1 then h else 0

private lemma internal (ht : G.IsTournament) {s h j : ℕ}
    (H : Level G (s+1) h) {A : Finset V} (ha : A.card = s)
    {U : Finset V} (sub : U ⊆ witnesses G A) (hu : U.card = j) :
    bonus j (witnesses G A).card h ≤ ((witnesses G U \ A) ∩ witnesses G A).card := by
  unfold bonus
  split
  · rename_i hj
    have emp := card_eq_zero.mp (hu.trans hj)
    subst U
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨by simp [witnesses],outside ht hx⟩,hx⟩
  split
  · rename_i hj
    obtain ⟨x,rfl⟩ := card_eq_one.mp (hu.trans hj)
    have out := outside ht (sub (mem_singleton_self x))
    apply (H (insert x A) (by rw [card_insert_of_notMem out,ha])).trans
    apply card_le_card
    intro y hy
    have w := (mem_filter.mp hy).2
    have hr : y ∈ witnesses G A :=
      mem_filter.mpr ⟨mem_univ _,fun z hz => w z (mem_insert_of_mem hz)⟩
    refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,outside ht hr⟩,hr⟩
    intro z hz
    rw [mem_singleton.mp hz]
    exact w x (mem_insert_self _ _)
  · exact Nat.zero_le _

/-- A single ceiling survives replacement of the unknown p by its cap P. -/
private lemma transport {j p P h r q x : ℕ} (hp : p ≤ P) (hj : j+h ≤ p)
    (gap : r+1 ≤ q-1)
    (check : (P-j-h)*(q-1) < (P-j)*r + bonus j P h)
    (row : (p-j)*r + bonus j p h ≤ (p-j-h)*x) : q ≤ x := by
  by_contra bad
  have xq : x ≤ q-1 := by omega
  have low := row.trans (Nat.mul_le_mul_left _ xq)
  have inc := Nat.mul_le_mul_left (P-p) gap
  rw [Nat.mul_add, Nat.mul_one] at inc
  rw [show P-j-h = (p-j-h)+(P-p) by omega,
      show P-j = (p-j)+(P-p) by omega, Nat.add_mul, Nat.add_mul] at check
  have extra : bonus j P h ≤ bonus j p h + (P-p) := by
    unfold bonus
    split <;> omega
  omega

/-- A lower bound uniform over all neighborhoods at level s of size at most P. -/
def Round (G : Digraph V) (s P j r : ℕ) : Prop :=
  ∀ A : Finset V, A.card = s → (witnesses G A).card ≤ P → LocalCount G A j r

theorem start (ht : G.IsTournament) {s P j r : ℕ}
    (L : Level G j r) (pos : 0 < j) : Round G s P j r :=
  fun A _ _ => L.localCount ht pos A

theorem descend (ht : G.IsTournament) {s P j h r q : ℕ}
    (H : Level G (s+1) h) (hn : s+1 ≤ Fintype.card V)
    (prev : Round G s P (j+1) r)
    (ok : 0 < h ∧ j ≤ h+1 ∧ r+1 ≤ q-1 ∧
      (P-j-h)*(q-1) < (P-j)*r + bonus j P h) :
    Round G s P j q := by
  intro A ha hp U sub hu
  have size := witness_amplification ht hn ok.1 H 1 A (by omega)
  rw [pow_one] at size
  apply transport hp (by omega) ok.2.2.1 ok.2.2.2
  exact (Nat.add_le_add (Nat.le_refl _) (internal ht H ha sub hu)).trans
    (extension_count ht H ha (prev A ha hp) sub hu)

/-- If a small neighborhood is impossible, every neighborhood is large. -/
theorem exclude {s P q : ℕ} (cert : Round G s P 0 q)
    (small : Fintype.card V < s+q) : Level G s (P+1) := by
  intro A ha
  by_contra bad
  have b := cert A ha (by omega) ∅ (empty_subset _) rfl
  have c := card_le_univ A
  have d : (witnesses G ∅ \ A).card = Fintype.card V - s := by
    rw [show witnesses G ∅ = univ by simp [witnesses],card_sdiff_of_subset (subset_univ A),
      card_univ,ha]
  rw [d] at b
  omega

/-- Eliminate the neighborhood size by a small/large alternative. -/
theorem unconditional (ht : G.IsTournament) {s P q : ℕ}
    (hn : s ≤ Fintype.card V) (cert : Round G s P 0 q) :
    min (s+q) ((P+2)*2^s-1) ≤ Fintype.card V := by
  by_cases small : Fintype.card V < s+q
  · have b := witness_amplification ht hn (Nat.succ_pos P) (exclude cert small) s ∅ (by simp)
    simp [witnesses] at b
    exact (min_le_right _ _).trans (Nat.sub_le_of_le_add b)
  · exact (min_le_left _ _).trans (by omega)

end Erdos902
#print axioms Erdos902.extension_count
#print axioms Erdos902.unconditional
