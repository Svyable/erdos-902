import Overlap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonasymptotic entropy form of the two counts in Zeel Patel's
Two counts for Schütte's tournament problem (15 December 2026), p. 3.
All logarithms are natural. Empty cells contribute zero. -/
namespace Erdos902
open Real

noncomputable def mass (x : ℝ) := x * log x
noncomputable def ent (x y : ℝ) := mass x - mass y - mass (x-y)
noncomputable def room (r : ℕ) := 1 + log ((r : ℝ)+1)

private lemma tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y*(log x - log y) ≤ x-y := by
  have t := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at t
  have b := mul_le_mul_of_nonneg_left t hy.le
  rwa [mul_sub y (x/y) 1, mul_div_cancel₀ _ hy.ne', mul_one] at b

private lemma fact_error (m : ℕ) :
    mass m - m ≤ log (m.factorial : ℝ) ∧
    log (m.factorial : ℝ) ≤ mass m - m + 1 + log m := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    by_cases e : m = 0
    · subst m
      simp [mass]
    have hp : 0 < (m : ℝ) := by positivity
    have hs : 0 < (m : ℝ)+1 := by positivity
    have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul hs.ne' hf.ne']
    unfold mass at *
    constructor
    · linarith [tangent _ _ hs hp]
    · linarith [tangent _ _ hp hs]

/-- One common error budget works for every cell up to r, including
both endpoints of the binomial row. -/
theorem choose_entropy {m j r : ℕ} (hj : j ≤ m) (hm : m ≤ r) :
    ent m j - 2*room r ≤ log (m.choose j : ℝ) ∧
    log (m.choose j : ℝ) ≤ ent m j + room r := by
  have bounds (i : ℕ) (hi : i ≤ r) :
      mass i - i ≤ log (i.factorial : ℝ) ∧
      log (i.factorial : ℝ) ≤ mass i - i + room r := by
    have le : log (i : ℝ) ≤ log ((r : ℝ)+1) := by
      by_cases h : i = 0
      · rw [h,Nat.cast_zero,log_zero]
        exact log_nonneg (by simp)
      apply log_le_log (by positivity)
      linarith [show (i : ℝ) ≤ r by exact_mod_cast hi]
    unfold room
    exact ⟨(fact_error i).1, by linarith [(fact_error i).2]⟩
  have a := bounds m hm
  have b := bounds j (hj.trans hm)
  have c := bounds (m-j) (by omega)
  have co : 0 < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have fp (i : ℕ) : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have eq : (m.choose j : ℝ) * j.factorial * (m-j).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have l := congrArg log eq
  rw [log_mul (mul_pos co (fp j)).ne' (fp _).ne', log_mul co.ne' (fp _).ne'] at l
  rw [Nat.cast_sub hj] at c
  unfold ent
  constructor <;> linarith

private lemma mass_div (x n : ℝ) (hn : 0 < n) :
    n * mass (x/n) = mass x - x*log n := by
  by_cases e : x = 0
  · simp [e,mass]
  unfold mass
  rw [log_div e hn.ne', ← mul_assoc, mul_div_cancel₀ _ hn.ne']
  ring

theorem ent_scale (x y n : ℝ) (hn : 0 < n) :
    n * ent (x/n) (y/n) = ent x y := by
  unfold ent
  rw [← sub_div, mul_sub, mul_sub, mass_div x n hn, mass_div y n hn, mass_div _ n hn]
  ring

private lemma sides {a b : ℕ} (h : 0 < a*b) : 0 < a ∧ 0 < b := by
  constructor
  · by_contra! he
    rw [show a = 0 by omega, zero_mul] at h
    omega
  · by_contra! he
    rw [show b = 0 by omega, mul_zero] at h
    omega

private lemma log_product {a b : ℕ} (h : 0 < a*b) :
    log ((a*b : ℕ) : ℝ) = log (a : ℝ) + log (b : ℝ) := by
  obtain ⟨x,y⟩ := sides h
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

set_option maxHeartbeats 800000 in
private lemma compare_cells {r n y N a i b j c k : ℕ}
    (nr : n ≤ r) (ny : n ≤ y) (yr : y ≤ r)
    (ar : a ≤ r) (br : b ≤ r) (cr : c ≤ r)
    (cover : r.choose n * y.choose n ≤
      (r+1)^4 * (N * ((a.choose i * b.choose j) * c.choose k))) :
    i ≤ a ∧ j ≤ b ∧ k ≤ c ∧
    ent r n + ent y n ≤ log (N : ℝ) + ent a i + ent b j + ent c k + 11*room r := by
  have pl := Nat.mul_pos (Nat.choose_pos nr) (Nat.choose_pos ny)
  have pr := pl.trans_le cover
  have pn := (sides pr).2
  have pc := (sides pn).2
  have pp := (sides pc).1
  have ia := Nat.choose_ne_zero_iff.mp (sides pp).1.ne'
  have jb := Nat.choose_ne_zero_iff.mp (sides pp).2.ne'
  have kc := Nat.choose_ne_zero_iff.mp (sides pc).2.ne'
  refine ⟨ia,jb,kc,?_⟩
  have l := log_le_log (show 0 < ((r.choose n * y.choose n : ℕ) : ℝ) by exact_mod_cast pl)
    (Nat.cast_le.mpr cover)
  rw [log_product pl, log_product pr, log_product pn, log_product pc, log_product pp,
    Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one] at l
  norm_num at l
  have extra : log ((r : ℝ)+1) ≤ room r := by unfold room; linarith
  linarith only [l,extra,(choose_entropy nr le_rfl).1,(choose_entropy ny yr).1,
    (choose_entropy ia ar).2,(choose_entropy jb br).2,(choose_entropy kc cr).2]

/-- Two finite entropy constraints on the same marked overlap.
The loss includes four logarithms for selection and seven factorial
error allowances. There is no limiting hypothesis. -/
theorem tournament_entropy {V : Type*} [Fintype V] {G : Digraph V}
    (ht : G.IsTournament) {n b c : ℕ} (hn : 0 < n) (prop : HasPropertyS G n) (S : Finset V)
    (hr : n ≤ (witnesses G S).card) (hb : n ≤ b)
    (B : Level G (S.card+1) b) (C : Level G (S.card+2) c) :
    let r := (witnesses G S).card
    let L := log (Fintype.card V : ℝ) + 11*room r
    ∃ y z t u : ℕ, b ≤ y ∧ b ≤ z ∧ c ≤ t ∧ y ≤ r ∧ z ≤ r ∧ t ≤ z ∧
      u ≤ n ∧ u ≤ z-t ∧ n-u ≤ r-y-(z-t) ∧ n ≤ y-t ∧ z-t ≤ r-y ∧
      ent r n + ent y n ≤ L + ent z u + ent (r-z : ℕ) (n-u : ℕ) + ent (y-t : ℕ) n ∧
      ent r n ≤ L + ent (z-t : ℕ) u + ent (r-y-(z-t) : ℕ) (n-u : ℕ) := by
  intro r L
  obtain ⟨y,z,t,u,w,by',bz,ct,yr,zr,tz,uhn,inside,_,low,left,right⟩ :=
    tournament_overlap_feasible ht hn prop S hr hb B C
  have one := compare_cells hr (hb.trans by') yr zr
    (Nat.sub_le r z) ((Nat.sub_le y t).trans yr) (low.trans (Nat.mul_le_mul_left _ left))
  rw [mul_comm (y.choose n)] at right
  have two := compare_cells hr (hb.trans by') yr ((Nat.sub_le z t).trans zr)
    ((Nat.sub_le (r-y) (z-t)).trans (Nat.sub_le r y)) yr (low.trans (Nat.mul_le_mul_left _ right))
  obtain ⟨_,_,nt,h1⟩ := one
  obtain ⟨uz,un,_,h2⟩ := two
  refine ⟨y,z,t,u,by',bz,ct,yr,zr,tz,uhn,uz,un,nt,inside,?_,?_⟩
  · unfold L
    linarith only [h1]
  · unfold L
    linarith only [h2]

end Erdos902
#print axioms Erdos902.choose_entropy
#print axioms Erdos902.ent_scale
#print axioms Erdos902.tournament_entropy
