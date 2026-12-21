import Ten
namespace Erdos902
open Real Filter

/-- Concrete bound for the total entropy error on all ten levels. -/
theorem explicit_rate {n : ℕ} (large : 5000000000000 ≤ n)
    (N r : ℕ) (hp : 0 < N) (cap : N ≤ n*2^n) (hr : r ≤ 800*n) :
    (log (N : ℝ) + 11*room r)/n ≤ log 2 + 0.0000000001 := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have size : (5000000000000 : ℝ) ≤ n := by exact_mod_cast large
  have lg : log 2 ≤ 0.7 := by
    have h := (log_box (show (1:ℝ) ≤ 2 by norm_num) (by norm_num) 3).2
    rw [div_one] at h
    exact h.trans (by norm_num [hiLog,series])
  have t := log_le_sub_one_of_pos (div_pos pos (by positivity : (0:ℝ) < 2^40))
  rw [log_div pos.ne' (by positivity),log_pow] at t
  have u := log_le_log (show 0 < (r : ℝ)+1 by positivity)
    (show (r : ℝ)+1 ≤ 2^10*(n : ℝ) by
      exact_mod_cast (show r+1 ≤ 2^10*n by omega))
  rw [log_mul (by positivity) pos.ne',log_pow] at u
  have l := log_le_log (show 0 < (N : ℝ) by exact_mod_cast hp)
    (show (N : ℝ) ≤ (n : ℝ)*2^n by exact_mod_cast cap)
  rw [log_mul pos.ne' (by positivity),log_pow] at l
  rw [div_le_iff₀ pos]
  unfold room
  norm_num at t u
  linarith only [t,u,lg,l,size]

def AtLevel (n i : ℕ) (a : ℝ) : Prop :=
  f n ≤ n*2^n → ∀ G : Digraph (Fin (f n)),
    G.IsTournament → HasPropertyS G n → Level G (n-i) ⌈a*n⌉₊

def SharedCut (a b c ε : ℝ) : Prop :=
  ∀ x y z t L : ℝ, x ≤ a → b ≤ y → b ≤ z → c ≤ t →
    y ≤ x → z ≤ x → t ≤ z → 1 ≤ y-t → 1 ≤ x-y →
    L ≤ log 2 + ε → ¬ Shared x y z t L

theorem shared_step {n i : ℕ} {a b c : ℝ} (large : 5000000000000 ≤ n) (hn : i+2 ≤ n)
    (ha : a ≤ 800) (hb : 1 ≤ b) (bad : SharedCut a b c 0.0000000001)
    (P : AtLevel n (i+1) b) (Q : AtLevel n i c) : AtLevel n (i+2) a := by
  intro cap G ht prop S hs
  let r := (witnesses G S).card
  have h : 0 < n := by omega
  have pos : 0 < (n : ℝ) := by exact_mod_cast h
  have hr := fresh ht prop S (by omega)
  by_contra! low
  have smaller : (r : ℝ) < a*n := Nat.lt_ceil.mp low
  have size : r ≤ 800*n := by
    exact_mod_cast (smaller.le.trans (mul_le_mul_of_nonneg_right ha pos.le))
  have minor (v : ℝ) : v ≤ (⌈v*n⌉₊ : ℝ)/n := (le_div_iff₀ pos).mpr (Nat.le_ceil _)
  have bn : n ≤ ⌈b*n⌉₊ := by
    exact_mod_cast (one_le_div pos).mp (hb.trans (minor b))
  have B : Level G (S.card+1) ⌈b*n⌉₊ := by
    rw [show S.card+1 = n-(i+1) by omega]
    exact P cap G ht prop
  have C : Level G (S.card+2) ⌈c*n⌉₊ := by
    rw [show S.card+2 = n-i by omega]
    exact Q cap G ht prop
  obtain ⟨y,z,t,by',bz,ct,yr,zr,tz,yt,xy,ok⟩ := tournament_shared ht h prop S hr bn B C
  rw [Fintype.card_fin] at ok
  exact bad _ y z t _ ((div_le_iff₀ pos).mpr smaller.le) ((minor b).trans by')
    ((minor b).trans bz) ((minor c).trans ct) yr zr tz yt xy
    (explicit_rate large _ r (h.trans_le (enough n)) cap size) ok


theorem fixed_step {n i : ℕ} {a b c : ℝ} (large : 5000000000000 ≤ n) (hn : i+2 ≤ n)
    (ha : a ≤ 800) (hb : 1 ≤ b) (bad : FixedCut a b c 0.0000000001)
    (P : AtLevel n (i+1) b) (Q : AtLevel n i c) : AtLevel n (i+2) a := by
  refine shared_step large hn ha hb ?_ P Q
  intro x y z t L xa by' bz ct yr zr tz yt xy small ok
  exact bad x y z t L xa by' bz ct yr zr tz yt xy small ok.1

set_option maxHeartbeats 1400000 in
theorem ten_levels {n : ℕ} (large : 5000000000000 ≤ n) : AtLevel n 10 789.54275266 := by
  have p0 : AtLevel n 0 0 := by
    intro _ G _ _ S _
    simp
  have p1 : AtLevel n 1 1 := by
    intro _ G ht prop S hs
    simpa using fresh ht prop S (by omega)
  have p2 : AtLevel n 2 2.56218338 :=
    fixed_step (i := 0) large (by omega) (by norm_num) (by norm_num) fixed2 p1 p0
  have p3 : AtLevel n 3 5.664203 :=
    fixed_step (i := 1) large (by omega) (by norm_num) (by norm_num) fixed3 p2 p1
  have p4 : AtLevel n 4 11.83943841 :=
    fixed_step (i := 2) large (by omega) (by norm_num) (by norm_num) fixed4 p3 p2
  have p5 : AtLevel n 5 24.1869492 :=
    fixed_step (i := 3) large (by omega) (by norm_num) (by norm_num) fixed5 p4 p3
  have p6 : AtLevel n 6 48.8764824 :=
    fixed_step (i := 4) large (by omega) (by norm_num) (by norm_num) fixed6 p5 p4
  have p7 : AtLevel n 7 98.2548889 :=
    fixed_step (i := 5) large (by omega) (by norm_num) (by norm_num) fixed7 p6 p5
  have p8 : AtLevel n 8 197.01041386 :=
    fixed_step (i := 6) large (by omega) (by norm_num) (by norm_num) fixed8 p7 p6
  have p9 : AtLevel n 9 394.5212972 :=
    fixed_step (i := 7) large (by omega) (by norm_num) (by norm_num) fixed9 p8 p7
  have p10 : AtLevel n 10 789.54275266 :=
    fixed_step (i := 8) large (by omega) (by norm_num) (by norm_num) fixed10 p9 p8
  exact p10

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- A finite transfer at any positive depth. The budget pays for the
lost levels, the paired-bound subtraction and the final extra unit. -/
theorem level_transfer {n i k d : ℕ} {a : ℝ} (hi : 1 ≤ i) (hn : i+1 ≤ n)
    (ha : 1 ≤ a) (kd : k ≤ d) (H : AtLevel n i a)
    (budget : (k:ℝ)*n*2^(i+1) + d*((i:ℝ)+4) ≤ d*(2*(a*n)+n)) :
    k*n*2^n ≤ d*f n := by
  by_cases cap : f n ≤ n*2^n
  · have mem : n ≤ f n ∧ ∃ G : Digraph (Fin (f n)), G.IsTournament ∧ HasPropertyS G n := by
      unfold f
      exact Nat.sInf_mem (tournament_exists n)
    obtain ⟨size,G,ht,hS⟩ := mem
    have W := H cap G ht hS
    let s := n-(i+1)
    have eq : n = (i+1)+s := by dsimp [s]; omega
    rw [show n-i = s+1 by omega] at W
    let h := ⌈a*n⌉₊
    have lower : a*n ≤ (h : ℝ) := Nat.le_ceil _
    have nh : n ≤ h := by
      exact_mod_cast (show (n : ℝ) ≤ h by
        linarith only [lower,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) n)])
    have z := paired_bound ht (by rw [Fintype.card_fin]; omega) W (by omega)
    rw [Fintype.card_fin] at z
    have scale : k*n*2^(i+1) + d ≤ d*(2*h+s-2) := by
      have e : (n:ℝ) = (i+1:ℝ)+s := by exact_mod_cast eq
      have realBound : (k:ℝ)*n*2^(i+1) + 3*d ≤ d*(2*h+s) := by
        have dn := Nat.cast_nonneg (α := ℝ) d
        linarith only [budget,mul_le_mul_of_nonneg_left lower dn,congrArg (fun u : ℝ => d*u) e]
      have natBound : k*n*2^(i+1) + 3*d ≤ d*(2*h+s) := by exact_mod_cast realBound
      rw [Nat.mul_sub]
      apply Nat.le_sub_of_add_le
      rw [Nat.add_assoc, show d+d*2 = 3*d by omega]
      exact natBound
    have r := Nat.mul_le_mul_right (2^s) scale
    rw [Nat.add_mul, Nat.mul_assoc d] at r
    have pow : (2:ℕ)^n = 2^(i+1)*2^s := by rw [← pow_add, ← eq]
    rw [pow, ← Nat.mul_assoc]
    have bound := Nat.mul_le_mul_left d z
    rw [Nat.mul_add, Nat.mul_one] at bound
    have extra : d ≤ d*2^s := Nat.le_mul_of_pos_right _ (by positivity)
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add (Nat.le_refl _) extra).trans (r.trans bound))
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul kd (Nat.le_of_not_ge cap)

/-- Effective ten-level lower bound. -/
theorem schutte_effective (n : ℕ) (large : 5000000000000 ≤ n) :
    7715261*n*2^n ≤ 10000000*f n := by
  refine level_transfer (by decide : 1 ≤ 10) (by omega) (by norm_num) (by decide) (ten_levels large) ?_
  have hs : (5000000000000 : ℝ) ≤ n := by exact_mod_cast large
  norm_num
  linarith

theorem schutte_ten :
    ∀ᶠ n : ℕ in atTop, (7715261/10000000 : ℝ)*n*2^n ≤ (f n : ℝ) := by
  filter_upwards [eventually_ge_atTop 5000000000000] with n hn
  have z : (7715261 : ℝ)*n*2^n ≤ 10000000*(f n : ℝ) := by
    exact_mod_cast schutte_effective n hn
  linarith

end Erdos902
#print axioms Erdos902.explicit_rate
#print axioms Erdos902.fixed_step
#print axioms Erdos902.ten_levels
#print axioms Erdos902.schutte_effective
#print axioms Erdos902.schutte_ten
#print axioms Erdos902.shared_step
#print axioms Erdos902.level_transfer
