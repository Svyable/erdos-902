import Pool
import Szekeres
import Mathlib.Tactic.Ring

/-!
# Pairing opposite extension levels

A closed bound for arbitrary multiplicity, independent of the size of
any chosen common neighborhood. No asymptotics or numerical search.
-/
namespace Erdos902
open Finset
open scoped Classical

private lemma compose_rate {a b c A B C D : ℕ}
    (left : A * b ≤ B * a) (right : C * c ≤ D * b) :
    (A*C)*c ≤ (B*D)*a := by
  calc
    _ = A*(C*c) := by ring
    _ ≤ A*(D*b) := Nat.mul_le_mul_left _ right
    _ = D*(A*b) := by ring
    _ ≤ D*(B*a) := Nat.mul_le_mul_left _ left
    _ = _ := by ring

/-- For opposite levels the two denominators have mean h−1. -/
private lemma opposite {h x y : ℕ} (sum : x+y+2 = 2*h) :
    4*(h+1)*(x*y) ≤ h*((h+x)*(h+y)) := by
  cases h with
  | zero => omega
  | succ z =>
    have e : x+y = 2*z := by omega
    have prod : x*y ≤ z*z := by
      rcases le_total x y with he | he
      · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show x ≤ z by omega)
        have hy : y = x+2*a := by omega
        rw [hy,ha]
        nlinarith
      · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show y ≤ z by omega)
        have hx : x = y+2*a := by omega
        rw [hx,ha]
        nlinarith
    have eq : (z+1+x)*(z+1+y) = (z+1)^2+(z+1)*(2*z)+x*y := by
      rw [← e]
      ring
    rw [eq]
    nlinarith [Nat.mul_le_mul_left (3*z+7) prod]

set_option maxHeartbeats 1500000 in
private lemma paired_chain (h k : ℕ) (hk : 2*k+4 ≤ h) (c : ℕ → ℕ)
    (step : ∀ j ≤ 2*k+2, (h+(h+k-j))*c (j+1) ≤ (h+k-j)*c j)
    (len j : ℕ) (symm : 2*j+len = 2*k+3) :
    (2^len*(h+len/2))*c (j+len) ≤ h*c j := by
  induction len using Nat.strong_induction_on generalizing j with
  | h len ih =>
    match len with
    | 0 => omega
    | 1 =>
      have mid := step j (by omega)
      rw [show h+k-j = h-1 by omega] at mid
      have le : (2*(h-1))*c (j+1) ≤ (h-1)*c j :=
        (Nat.mul_le_mul_right _ (by omega : 2*(h-1) ≤ h+(h-1))).trans mid
      rw [Nat.mul_comm 2 (h-1), Nat.mul_assoc] at le
      have b := Nat.le_of_mul_le_mul_left le (by omega : 0 < h-1)
      change (2*h)*c (j+1) ≤ h*c j
      rw [Nat.mul_comm 2 h, Nat.mul_assoc]
      exact Nat.mul_le_mul_left h b
    | l+2 =>
      let x := h+k-j
      let y := h+k-(j+1+l)
      have mid := ih l (by omega) (j+1) (by omega)
      have chain := compose_rate (compose_rate (step j (by omega)) mid)
        (step (j+1+l) (by omega))
      rw [show j+1+l+1 = j+(l+2) by omega] at chain
      have factor : h * (x*y) * (2^(l+2)*(h+(l+2)/2)) ≤
          h * ((h+x)*(2^l*(h+l/2))*(h+y)) := by
        have op := opposite (h := h) (x := x) (y := y) (by unfold x y; omega)
        have gain : h*(h+(l+2)/2) ≤ (h+1)*(h+l/2) := by
          rw [show (l+2)/2 = l/2+1 by omega]
          calc
            _ ≤ h*(h+(l/2+1)) + l/2 := Nat.le_add_right _ _
            _ = _ := by ring
        calc
          _ = (2^l*4*(x*y))*(h*(h+(l+2)/2)) := by rw [pow_add]; ring
          _ ≤ (2^l*4*(x*y))*((h+1)*(h+l/2)) := Nat.mul_le_mul_left _ gain
          _ = (2^l*(h+l/2))*(4*(h+1)*(x*y)) := by ring
          _ ≤ (2^l*(h+l/2))*(h*((h+x)*(h+y))) := Nat.mul_le_mul_left _ op
          _ = _ := by ring
      apply Nat.le_of_mul_le_mul_left _ (show 0 < h*(x*y) by
        have hx : 0 < x := by unfold x; omega
        have hy : 0 < y := by unfold y; omega
        have hp : 0 < h := by omega
        positivity)
      calc
        _ = (h*(x*y)*(2^(l+2)*(h+(l+2)/2)))*c (j+(l+2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ factor
        _ = h * (((h+x)*(2^l*(h+l/2))*(h+y))*c (j+(l+2))) := by ring
        _ ≤ h * ((x*h*y)*c j) := Nat.mul_le_mul_left _ chain
        _ = _ := by ring

variable {V : Type*} [Fintype V] {G : Digraph V}

set_option maxHeartbeats 1500000 in
/-- A small neighborhood already forces a global bound. -/
theorem small_pool (ht : G.IsTournament) {s h k : ℕ}
    (hn : s+1 ≤ Fintype.card V) (H : Level G (s+1) h)
    (hs : 2*k+2 ≤ s) (hk : 2*k+4 ≤ h)
    (large : ¬ Level G s (2*h+k+1)) :
    (2*(h+(k+1)))*2^s ≤ Fintype.card V := by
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
  have step (j : ℕ) (hj : j ≤ 2*k+2) :
      (h+(h+k-j))*c (j+1) ≤ (h+k-j)*c j := by
    obtain ⟨U,sub,hu,eq⟩ := mins j (by omega)
    have localNext : LocalCount G A (j+1) (c (j+1)) := by
      intro T hT he
      exact Nat.sInf_le (s := counts (j+1)) ⟨T,hT,he,rfl⟩
    have row := extension_count ht H ha localNext sub hu
    rw [eq] at row
    have b : (p-j)*c (j+1) ≤ (p-j-h)*c j :=
      (Nat.le_add_right _ _).trans row
    have cm : c (j+1) ≤ c j :=
      Nat.le_of_mul_le_mul_left (b.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
        (by omega : 0 < p-j)
    have lift := Nat.mul_le_mul_left (P-p) cm
    rw [show h+(h+k-j) = (p-j)+(P-p) by dsimp [P] at hp ⊢; omega,
        show h+k-j = (p-j-h)+(P-p) by dsimp [P] at hp ⊢; omega, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add b lift
  have top : h*2^(s-(2*k+2)) ≤ c (2*k+3) := by
    obtain ⟨U,sub,hu,eq⟩ := mins (2*k+3) (by omega)
    have L : Level G (2*k+3) (h*2^(s-(2*k+2))) := by
      intro T hT
      have b := witness_amplification ht hn (by omega : 0 < h) H (s-(2*k+2)) T (by omega)
      have pos : 0 < 2^(s-(2*k+2)) := by positivity
      rw [Nat.add_mul, Nat.one_mul] at b
      omega
    rw [← eq]
    exact L.localCount ht (by omega) A U sub hu
  have bot : c 0 ≤ Fintype.card V := by
    obtain ⟨U,_,_,eq⟩ := mins 0 (Nat.zero_le _)
    rw [← eq]
    exact card_le_univ _
  have b := paired_chain h k hk c step (2*k+3) 0 (by omega)
  rw [Nat.zero_add,show (2*k+3)/2 = k+1 by omega] at b
  have big : (2*(h+(k+1)))*2^s ≤ Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < h by omega)
    calc
      _ = (2^(2*k+3)*(h+(k+1)))*(h*2^(s-(2*k+2))) := by
        rw [show 2^(2*k+3) = 2^(2*k+2)*2 by rw [pow_succ]]
        conv_lhs => rw [show 2^s = 2^(2*k+2)*2^(s-(2*k+2)) by
          rw [← pow_add, Nat.add_sub_of_le hs]]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ top
      _ ≤ _ := b
      _ ≤ _ := Nat.mul_le_mul_left h bot
  exact big

/-- Repeat the alternative on the next level whenever the pool is large.
The bound holds for every order and eliminates the size of the chosen pool. -/
theorem paired_bound (ht : G.IsTournament) {s h : ℕ}
    (hn : s+1 ≤ Fintype.card V) (H : Level G (s+1) h) (hh : s+2 ≤ h) :
    (2*h+s-2)*2^s ≤ Fintype.card V + 1 := by
  induction s generalizing h with
  | zero =>
    have b := witness_amplification ht hn (by omega : 0 < h) H 1 ∅ (by simp)
    simp [witnesses] at b
    rw [pow_zero,Nat.mul_one]
    omega
  | succ s ih =>
    by_cases low : s+1 ≤ 4
    · have b := witness_amplification ht hn (by omega : 0 < h) H (s+1+1) ∅ (by simp)
      rw [show (witnesses G ∅).card = Fintype.card V by simp [witnesses]] at b
      rw [pow_succ 2 (s+1), Nat.mul_comm (2^(s+1)) 2, ← Nat.mul_assoc] at b
      exact (Nat.mul_le_mul_right _ (by omega : 2*h+(s+1)-2 ≤ (h+1)*2)).trans b
    let k := (s-1)/2
    by_cases large : Level G (s+1) (2*h+k+1)
    · have b := ih (h := 2*h+k+1) (by omega) large (by omega)
      rw [pow_succ, Nat.mul_comm (2^s) 2, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (by dsimp [k]; omega :
        (2*h+(s+1)-2)*2 ≤ 2*(2*h+k+1)+s-2)).trans b
    · have b := small_pool ht hn H (by dsimp [k]; omega : 2*k+2 ≤ s+1)
        (by dsimp [k]; omega) large
      exact (Nat.mul_le_mul_right _ (by dsimp [k]; omega :
        2*h+(s+1)-2 ≤ 2*(h+(k+1)))).trans (b.trans (Nat.le_succ _))

/-- A uniform improvement for arbitrary positive multiplicity. -/
theorem multiplicity_bound (ht : G.IsTournament) {s t : ℕ}
    (hn : s+2 ≤ Fintype.card V) (pos : 0 < t)
    (H : Level G (s+2) t) :
    (2 * max (s+2+t) (2*t+1) + s - 2) * 2^s ≤ Fintype.card V + 1 := by
  have next : Level G (s+1) (max (s+2+t) (2*t+1)) := by
    intro A ha
    refine max_le (fresh_witnesses ht hn pos H A (by omega)) ?_
    have b := witness_amplification ht hn pos H 1 A (by omega)
    rw [pow_one] at b
    omega
  exact paired_bound ht (by omega) next (by omega)

/-- FC's f, specialized to multiplicity one. -/
theorem paired_f (s : ℕ) :
    (3*s+4)*2^s - 1 ≤ f (s+2) := by
  obtain ⟨m,hm,hG⟩ := tournament_exists (s+2)
  refine le_csInf ⟨m,hm,hG⟩ ?_
  rintro l ⟨hl,G,ht,hS⟩
  have one {W : Type} [Fintype W] {T : Digraph W}
      (hh : HasPropertyS T (s+2)) : Level T (s+2) 1 := by
    intro F hF
    obtain ⟨x,_,hx⟩ := hh F hF
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have b := multiplicity_bound ht (by simpa using hl : s+2 ≤ Fintype.card (Fin l))
    (by decide : 0 < 1) (one hS)
  rw [Fintype.card_fin,show 2*max (s+2+1) (2*1+1)+s-2 = 3*s+4 by omega] at b
  exact Nat.sub_le_of_le_add b

end Erdos902
#print axioms Erdos902.paired_bound
#print axioms Erdos902.multiplicity_bound
#print axioms Erdos902.paired_f
