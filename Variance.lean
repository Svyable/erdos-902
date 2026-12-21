import Paired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The quadratic loss in the normalized extension ratio. -/
namespace Erdos902
open Finset
open scoped Classical

private def potential (h k j : ℝ) :=
  46*h*j*k - 23*h*j*(j-1) - 18*j*k^2 + 18*k*j*(j-1) - 3*j*(j-1)*(2*j-1)

private lemma ratio (h d : ℝ) (hh : 0 < h) (lo : 0 < 2*h+d) (hi : 9*d ≤ 5*h) :
    2*(h+d)/(2*h+d) ≤ Real.exp ((46*h*d-18*d^2)/(92*h^2)) := by
  apply le_trans _ (Real.add_one_le_exp _)
  field_simp
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hi)]

private lemma decay (h k m : ℝ) (hh : 0 < h) (hm : 0 ≤ m)
    (budget : 46*h*(2*k+5)+3 ≤ 3*m^2+46*h*m) :
    h+m ≤ h * Real.exp (-(potential h k m / (92*h^2))) := by
  have z : potential h k m ≤ -(92*h*m) := by
    unfold potential
    linarith [mul_le_mul_of_nonneg_right budget hm,
      mul_nonneg hm (sq_nonneg (2*k+1-m))]
  have a : m/h ≤ -(potential h k m / (92*h^2)) := by
    field_simp
    linarith
  calc
    h+m = h * (m/h+1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((show m/h+1 ≤ -(potential h k m / (92*h^2))+1 by linarith).trans (Real.add_one_le_exp _)) hh.le

set_option maxHeartbeats 1500000 in
private lemma variance_chain (h k m : ℕ) (hm : m ≤ h) (hh : 0 < h) (hk : 9*k ≤ 5*h)
    (budget : 46*h*(2*k+5)+3 ≤ 3*m^2+46*h*m)
    (c : ℕ → ℕ) (top : h ≤ c m)
    (step : ∀ j < m, (h+(h+k-j))*c (j+1) ≤ (h+k-j)*c j) :
    (h+m)*2^m ≤ c 0 := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  let F (j : ℕ) := potential h k j / (92*(h : ℝ)^2)
  have cum (j : ℕ) (hj : j ≤ m) :
      (c j : ℝ)*2^j ≤ (c 0 : ℝ)*Real.exp (F j) := by
    induction j with
    | zero => simp [F, potential]
    | succ j ih =>
      let d : ℝ := (k : ℝ)-j
      have hjh : (j : ℝ) < h := by exact_mod_cast (show j < h by omega)
      have l : 0 < 2*(h : ℝ)+d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have u : 9*d ≤ 5*h := by
        dsimp [d]
        linarith [show 9*(k : ℝ) ≤ 5*h by exact_mod_cast hk, Nat.cast_nonneg (α := ℝ) j]
      have b : ((h : ℝ)+↑(h+k-j))*(c (j+1) : ℝ) ≤ ↑(h+k-j)*(c j : ℝ) := by
        exact_mod_cast step j hj
      rw [Nat.cast_sub (by omega : j ≤ h+k), Nat.cast_add] at b
      have a : (c (j+1) : ℝ)*2 ≤ (c j : ℝ)*(2*(h+d)/(2*h+d)) := by
        rw [← mul_div_assoc, le_div_iff₀ l]
        dsimp [d]
        linarith
      have diff : F (j+1) = F j + (46*h*d-18*d^2)/(92*(h : ℝ)^2) := by
        simp only [F, potential, Nat.cast_add, Nat.cast_one, d]
        ring
      rw [diff, Real.exp_add, ← mul_assoc, pow_succ, mul_comm ((2:ℝ)^j), ← mul_assoc]
      calc
        _ ≤ (c j : ℝ)*(2*(h+d)/(2*h+d))*2^j :=
          mul_le_mul_of_nonneg_right a (by positivity)
        _ = (c j : ℝ)*2^j*(2*(h+d)/(2*h+d)) := by ring
        _ ≤ _ := mul_le_mul (ih (by omega)) (ratio h d hp l u)
          (by apply div_nonneg _ l.le; dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) k])
          (by positivity)
  have endpt := decay h k m hp (Nat.cast_nonneg m) (by exact_mod_cast budget)
  have bound : ((h : ℝ)+m)*2^m ≤ (c 0 : ℝ) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right endpt (by positivity : (0 : ℝ) ≤ 2^m)
      _ = (h : ℝ)*2^m * Real.exp (-(F m)) := by unfold F; ring
      _ ≤ ((c 0 : ℝ)*Real.exp (F m))*Real.exp (-(F m)) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ c m by exact_mod_cast top)
            (by positivity : (0 : ℝ) ≤ 2^m)).trans (cum m le_rfl)) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact_mod_cast bound

variable {V : Type*} [Fintype V] {G : Digraph V}

set_option maxHeartbeats 1500000 in
theorem variance_small (ht : G.IsTournament) {s h k : ℕ}
    (hn : s+1 ≤ Fintype.card V) (H : Level G (s+1) h)
    (hh : s+1 ≤ h) (hk : 9*k ≤ 5*h)
    (budget : 46*h*(2*k+5)+3 ≤ 3*(s+1)^2+46*h*(s+1))
    (large : ¬ Level G s (2*h+k+1)) :
    (h+(s+1))*2^(s+1) + (s+1) ≤ Fintype.card V := by
  let P := 2*h+k
  unfold Level at large
  obtain ⟨A,ha'⟩ := not_forall.mp large
  have ha : A.card = s := by by_contra h'; exact ha' (fun he => False.elim (h' he))
  have small : ¬ (2*h+k+1 ≤ (witnesses G A).card) := fun h' => ha' (fun _ => h')
  let R := witnesses G A
  let p := R.card
  have hp : p ≤ P := Nat.le_of_lt_succ (Nat.lt_of_not_ge small)
  have lo : 2*h+1 ≤ p := by
    have b := witness_amplification ht hn (by omega : 0 < h) H 1 A (by omega)
    rw [pow_one] at b
    change 2*h+1 ≤ (witnesses G A).card
    omega
  let counts (j : ℕ) : Set ℕ := {r | ∃ U ⊆ R, U.card = j ∧ (witnesses G U \ A).card = r}
  let c (j : ℕ) := sInf (counts j)
  have mins (j : ℕ) (hj : j ≤ p) : ∃ U ⊆ R, U.card = j ∧ (witnesses G U \ A).card = c j := by
    obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (s := R) hj
    exact Nat.sInf_mem (show (counts j).Nonempty from ⟨_,U,hU,hu,rfl⟩)
  -- Charge the whole initial intersection before lifting to the cutoff.
  let d (j : ℕ) := c j - if j = 0 then 1 else 0
  have step (j : ℕ) (hj : j < s+1) :
      (h+(h+k-j))*d (j+1) ≤ (h+k-j)*d j := by
    rw [show d (j+1) = c (j+1) by simp [d]]
    obtain ⟨U,sub,hu,eq⟩ := mins j (by omega)
    have localNext : LocalCount G A (j+1) (c (j+1)) := by
      intro T hT he
      exact Nat.sInf_le (s := counts (j+1)) ⟨T,hT,he,rfl⟩
    have row := extension_count ht H ha localNext sub hu
    rw [eq] at row
    have b : (p-j)*c (j+1) ≤ (p-j-h)*d j := by
      by_cases z : j = 0
      · rw [z] at hu row ⊢
        have allR : (witnesses G U \ A) ∩ witnesses G A = R := by
          rw [card_eq_zero.mp hu]
          refine Subset.antisymm inter_subset_right ?_
          intro x hx
          exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨by simp [witnesses],
            fun hxa => ht.1 x ((mem_filter.mp hx).2 x hxa)⟩, hx⟩
        rw [allR] at row
        change (p-0)*c (0+1)+p ≤ (p-0-h)*c 0 at row
        rw [show d 0 = c 0 - 1 by simp [d], Nat.mul_sub, Nat.mul_one]
        omega
      · rw [show d j = c j by simp [d,z]]
        exact (Nat.le_add_right _ _).trans row
    have cm : c (j+1) ≤ d j :=
      Nat.le_of_mul_le_mul_left (b.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
        (by omega : 0 < p-j)
    have lift := Nat.mul_le_mul_left (P-p) cm
    rw [show h+(h+k-j) = (p-j)+(P-p) by dsimp [P] at hp ⊢; omega,
        show h+k-j = (p-j-h)+(P-p) by dsimp [P] at hp ⊢; omega, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add b lift
  have top : h ≤ d (s+1) := by
    rw [show d (s+1) = c (s+1) by simp [d]]
    obtain ⟨U,sub,hu,eq⟩ := mins (s+1) (by omega)
    rw [← eq]
    exact H.localCount ht (by omega) A U sub hu
  have bot : d 0 + (s+1) ≤ Fintype.card V := by
    obtain ⟨U,_,hu,eq⟩ := mins 0 (Nat.zero_le _)
    rw [show d 0 = c 0 - 1 by simp [d], ← eq, card_eq_zero.mp hu,
      show witnesses G ∅ = univ by ext; simp [witnesses],
      card_sdiff_of_subset (subset_univ A), card_univ, ha]
    omega
  exact (Nat.add_le_add_right (variance_chain h k (s+1) hh (by omega) hk budget d top step)
    (s+1)).trans bot

/-- Universal in the tournament. The numerical parameter k controls the split. -/
theorem variance_bound (ht : G.IsTournament) {s h k : ℕ}
    (hn : s+2 ≤ Fintype.card V) (H : Level G (s+2) h)
    (hh : s+2 ≤ h) (hk : 9*k ≤ 5*(s+2))
    (budget : 46*h*(2*k+5)+3 ≤ 3*(s+2)^2+46*h*(s+2)) :
    (4*h+2*k+s)*2^s ≤ Fintype.card V + 1 := by
  by_cases large : Level G (s+1) (2*h+k+1)
  · have b := paired_bound ht (by omega) large (by omega)
    exact (Nat.mul_le_mul_right _ (by omega : 4*h+2*k+s ≤ 2*(2*h+k+1)+s-2)).trans b
  · have b := variance_small ht hn H hh (by omega : 9*k ≤ 5*h) budget large
    rw [show 2^(s+2) = 4*2^s by ring, ← Nat.mul_assoc] at b
    exact (Nat.mul_le_mul_right _ (by omega : 4*h+2*k+s ≤ (h+(s+2))*4)).trans
      ((Nat.le_add_right _ _).trans (b.trans (Nat.le_succ _)))

/-- Explicit parameter for every positive witness multiplicity. -/
theorem variance_multiple (ht : G.IsTournament) {s t : ℕ}
    (hs : 3 ≤ s) (hn : s+3 ≤ Fintype.card V) (pos : 0 < t)
    (H : Level G (s+3) t) :
    let h := max (s+3+t) (2*t+1)
    let k := min (5*(s+2)/9) ((s-3)/2 + (3*(s+2)^2-3)/(92*h))
    (4*h+2*k+s)*2^s ≤ Fintype.card V + 1 := by
  intro h k
  have next : Level G (s+2) h := by
    intro A ha
    refine max_le (fresh_witnesses ht hn pos H A (by omega)) ?_
    have b := witness_amplification ht hn pos H 1 A (by omega)
    rw [pow_one] at b
    omega
  apply variance_bound ht (s := s) (k := k) (by omega) next (by dsimp [h]; omega) (by dsimp [k]; omega)
  let q := (3*(s+2)^2-3)/(92*h)
  have rem : 92*h*q ≤ 3*(s+2)^2-3 := Nat.mul_div_le _ _
  have cut : 2*k+5 ≤ s+2+2*q := by
    have : k ≤ (s-3)/2+q := min_le_right _ _
    omega
  have sq : 1 ≤ (s+2)^2 := by nlinarith
  have r : 92*h*q+3 ≤ 3*(s+2)^2 := by omega
  linarith [Nat.mul_le_mul_left (46*h) cut]

/-- A finite lower bound with leading coefficient 279/368. -/
theorem variance_f (s : ℕ) (hs : 4 ≤ s) :
    (5*s+16+2*((49*s-138)/92))*2^s - 1 ≤ f (s+3) := by
  obtain ⟨m,hm,hG⟩ := tournament_exists (s+3)
  refine le_csInf ⟨m,hm,hG⟩ ?_
  rintro l ⟨hl,G,ht,hS⟩
  have one {W : Type} [Fintype W] {T : Digraph W}
      (hh : HasPropertyS T (s+3)) : Level T (s+3) 1 := by
    intro F hF
    obtain ⟨x,_,hx⟩ := hh F hF
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hn : s+3 ≤ Fintype.card (Fin l) := by simpa using hl
  have next : Level G (s+2) (s+4) := by
    intro A ha
    exact fresh_witnesses ht hn (by decide : 0 < 1) (one hS) A (by omega)
  let k := (49*s-138)/92
  have budget : 46*(s+4)*(2*k+5)+3 ≤ 3*(s+2)^2+46*(s+4)*(s+2) := by
    have b : 92*k+138 ≤ 49*s := by dsimp [k]; omega
    nlinarith [Nat.mul_le_mul_left (s+4) b]
  have b := variance_bound ht (by omega) next (by omega) (by dsimp [k]; omega : 9*k ≤ 5*(s+2)) budget
  rw [Fintype.card_fin, show 4*(s+4)+2*k+s = 5*s+16+2*((49*s-138)/92) by dsimp [k]; omega] at b
  exact Nat.sub_le_of_le_add b

end Erdos902
#print axioms Erdos902.variance_small
#print axioms Erdos902.variance_multiple
#print axioms Erdos902.variance_bound
#print axioms Erdos902.variance_f
