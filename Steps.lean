import Pressure
import Iterate
import Mathlib.Algebra.Order.Floor.Ring

namespace Erdos902
open Filter Real Finset
open scoped Topology Classical

/-- The finite error is uniform in both the order and the pool size. -/
theorem uniform_rate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N r : ℕ, 0 < N → N ≤ n*2^n → r ≤ 200*n →
      (log (N : ℝ) + 11*room r)/n ≤ log 2 + ε := by
  have lim : Tendsto (fun n : ℕ => log (n : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let K := 11 * (1 + log 201)
  have small : Tendsto (fun n : ℕ => K/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have bound : Tendsto (fun n : ℕ => 12 * (log (n : ℝ)/n) + K/n) atTop (𝓝 0) := by
    simpa using (lim.const_mul 12).add small
  filter_upwards [bound.eventually (ge_mem_nhds he), eventually_ge_atTop 1] with n err hn
  intro N r hp cap hr
  have a : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) := by linarith
  have l := log_le_log (show 0 < (N : ℝ) by exact_mod_cast hp)
    (show (N : ℝ) ≤ (n : ℝ)*2^n by exact_mod_cast cap)
  rw [log_mul pos.ne' (by positivity),log_pow] at l
  have u := log_le_log (show 0 < (r : ℝ)+1 by positivity)
    (show (r : ℝ)+1 ≤ 201*(n : ℝ) by exact_mod_cast (show r+1 ≤ 201*n by omega))
  rw [log_mul (by norm_num) pos.ne'] at u
  change 12 * (log (n : ℝ)/n) + K/n ≤ ε at err
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ pos] at err
  rw [div_le_iff₀ pos]
  unfold K at err
  unfold room
  linarith

/-- A strictly separated real obstruction. L includes the finite counting
loss. A certificate must tolerate a positive excess over log 2. -/
def FixedCut (a b c ε : ℝ) : Prop :=
  ∀ x y z t L : ℝ, x ≤ a → b ≤ y → b ≤ z → c ≤ t →
    y ≤ x → z ≤ x → t ≤ z → 1 ≤ y-t → 1 ≤ x-y →
    L ≤ log 2 + ε → ¬ Compatible x y z t L

def Excludes (a b c : ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧ FixedCut a b c ε

def Band (i : ℕ) (a : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, f n ≤ n*2^n → ∀ G : Digraph (Fin (f n)),
    G.IsTournament → HasPropertyS G n → Level G (n-i) ⌈a*n⌉₊

lemma enough (n : ℕ) : n ≤ f n := by
  unfold f
  exact (Nat.sInf_mem (s := {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m),
    G.IsTournament ∧ HasPropertyS G n}) (tournament_exists n)).1

lemma fresh {n : ℕ} {G : Digraph (Fin (f n))} (ht : G.IsTournament)
    (prop : HasPropertyS G n) (S : Finset (Fin (f n))) (hs : S.card < n) :
    n ≤ (witnesses G S).card := by
  have one {W : Type} [Fintype W] {T : Digraph W} (hh : HasPropertyS T n) : Level T n 1 := by
    intro F hF
    obtain ⟨x,_,hx⟩ := hh F hF
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have H := fresh_witnesses ht (by simpa using enough n : n ≤ Fintype.card (Fin (f n)))
    (by decide : 0 < 1) (one prop) S hs
  omega

theorem band_step {i : ℕ} {a b c : ℝ} (ha : a ≤ 200) (hb : 1 ≤ b)
    (cut : Excludes a b c) (prev : Band (i+1) b) (prior : Band i c) : Band (i+2) a := by
  obtain ⟨ε,he,bad⟩ := cut
  unfold Band at *
  filter_upwards [prev,prior,uniform_rate he,eventually_ge_atTop (i+2)] with n P Q rate hn
  intro cap G ht prop S hs
  let r := (witnesses G S).card
  have h : 0 < n := by omega
  have pos : 0 < (n : ℝ) := by exact_mod_cast h
  have hr := fresh ht prop S (by omega)
  by_contra! low
  have smaller : (r : ℝ) < a*n := Nat.lt_ceil.mp low
  have size : r ≤ 200*n := by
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
  obtain ⟨y,z,t,by',bz,ct,yr,zr,tz,yt,xy,ok⟩ := tournament_pressure ht h prop S hr bn B C
  rw [Fintype.card_fin] at ok
  exact bad _ y z t _ ((div_le_iff₀ pos).mpr smaller.le) ((minor b).trans by')
    ((minor b).trans bz) ((minor c).trans ct) yr zr tz yt xy
    (rate _ r (h.trans_le (enough n)) cap size) ok

/-- The remaining scalar hypotheses, with the thresholds from Patel's
15 December note. No tournament or asymptotic quantifiers remain. -/
structure SevenCuts : Prop where
  cut2 : Excludes 2.562183 1 0
  cut3 : Excludes 5.66419 2.562183 1
  cut4 : Excludes 11.839412 5.66419 2.562183
  cut5 : Excludes 24.18689 11.839412 5.66419
  cut6 : Excludes 48.87636 24.18689 11.839412
  cut7 : Excludes 98.25464 48.87636 24.18689
  cut8 : Excludes 197.00990 98.25464 48.87636

theorem profile_of_cuts (cuts : SevenCuts) : ∀ᶠ n in atTop, EighthProfile n := by
  have p0 : Band 0 0 := by
    refine Eventually.of_forall ?_
    intro n _ G _ _ S _
    simp
  have p1 : Band 1 1 := by
    unfold Band
    filter_upwards [eventually_ge_atTop 1] with n hn
    intro _ G ht prop S hs
    simpa using fresh ht prop S (by omega)
  have p2 : Band 2 2.562183 := band_step (i := 0) (by norm_num) (by norm_num) cuts.cut2 p1 p0
  have p3 : Band 3 5.66419 := band_step (i := 1) (by norm_num) (by norm_num) cuts.cut3 p2 p1
  have p4 : Band 4 11.839412 := band_step (i := 2) (by norm_num) (by norm_num) cuts.cut4 p3 p2
  have p5 : Band 5 24.18689 := band_step (i := 3) (by norm_num) (by norm_num) cuts.cut5 p4 p3
  have p6 : Band 6 48.87636 := band_step (i := 4) (by norm_num) (by norm_num) cuts.cut6 p5 p4
  have p7 : Band 7 98.25464 := band_step (i := 5) (by norm_num) (by norm_num) cuts.cut7 p6 p5
  have p8 : Band 8 197.00990 := band_step (i := 6) (by norm_num) (by norm_num) cuts.cut8 p7 p6
  unfold Band at p8
  filter_upwards [p8] with n p
  intro cap G ht prop S hs
  apply le_trans _ (p cap G ht prop S hs)
  have floor : 100000 * (19700989*n/100000) ≤ 19700989*n := Nat.mul_div_le _ _
  have cast : (100000 : ℝ) * ↑(19700989*n/100000 : ℕ) ≤ 19700989*(n : ℝ) := by
    exact_mod_cast floor
  have l : (↑(19700989*n/100000 : ℕ) : ℝ) ≤ 197.00990*(n : ℝ) := by
    linarith only [cast, Nat.cast_nonneg (α := ℝ) n]
  exact Nat.cast_le.mp (l.trans (Nat.le_ceil _))

theorem gain_of_cuts (cuts : SevenCuts) :
    ∀ᶠ n : ℕ in atTop, (7715233/10000000 : ℝ) * n * 2^n ≤ (f n : ℝ) :=
  eventual_transfer (profile_of_cuts cuts)

end Erdos902
#print axioms Erdos902.uniform_rate
#print axioms Erdos902.band_step
#print axioms Erdos902.profile_of_cuts
#print axioms Erdos902.gain_of_cuts
