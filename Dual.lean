import Shared
namespace Erdos902
open Filter

theorem direct3 : SharedCut 5.664255 2.56218338 1 0.0000000001 := by
  intro x y z t L xa by' bz ct _ _ _ yt xy small
  exact shared_three xa by' bz ct yt xy small

set_option maxRecDepth 14000
set_option maxHeartbeats 15000000

theorem direct4 : FixedCut 11.839542316 5.664255 2.56218338 0.0000000001 := by
  apply ordinary_direct (by norm_num)
  apply cap_check 6 <;> norm_num [major,hiLog,loLog,series]

private theorem dualPiece5_0 : ∀ y : ℝ, 11.839542316 ≤ y → y ≤ 11.840939955 →
    RadiusAt 24.187157911 11.839542316 5.664255 11.840264359 0.0000000001 y := by
  apply segment (r := 0.005531493) (s := 0.005120624)
  all_goals try solve | norm_num [weight]
  · apply end_check 5 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 5 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

theorem direct5 : FixedCut 24.187157911 11.839542316 5.664255 0.0000000001 := by
  apply dualPiecewise_cut (d := 11.840939955) (v := 11.840264359)
  all_goals try solve | norm_num
  · apply cap_check 5 <;> norm_num [major,hiLog,loLog,series]
  · exact dualPiece5_0

theorem direct6 : FixedCut 48.876899809 24.187157911 11.839542316 0.0000000001 := by
  apply ordinary_direct (by norm_num)
  apply cap_check 4 <;> norm_num [major,hiLog,loLog,series]

private theorem dualPiece7_0 : ∀ y : ℝ, 48.876899809 ≤ y → y ≤ 48.877224023 →
    RadiusAt 98.255726705 48.876899809 24.187157911 48.877063177 0.0000000001 y := by
  apply segment (r := 0.001292825) (s := 0.00126969)
  all_goals try solve | norm_num [weight]
  · apply end_check 4 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 4 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

theorem direct7 : FixedCut 98.255726705 48.876899809 24.187157911 0.0000000001 := by
  apply dualPiecewise_cut (d := 48.877224023) (v := 48.877063177)
  all_goals try solve | norm_num
  · apply cap_check 4 <;> norm_num [major,hiLog,loLog,series]
  · exact dualPiece7_0

theorem direct8 : FixedCut 197.012089481 98.255726705 48.876899809 0.0000000001 := by
  apply ordinary_direct (by norm_num)
  apply cap_check 3 <;> norm_num [major,hiLog,loLog,series]

private theorem dualPiece9_0 : ∀ y : ℝ, 197.012089481 ≤ y → y ≤ 197.012169109 →
    RadiusAt 394.524655338 197.012089481 98.255726705 197.012129394 0.0000000001 y := by
  apply segment (r := 0.000318111) (s := 0.000316677)
  all_goals try solve | norm_num [weight]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

theorem direct9 : FixedCut 394.524655338 197.012089481 98.255726705 0.0000000001 := by
  apply dualPiecewise_cut (d := 197.012169109) (v := 197.012129394)
  all_goals try solve | norm_num
  · apply cap_check 3 <;> norm_num [major,hiLog,loLog,series]
  · exact dualPiece9_0

theorem direct10 : FixedCut 789.549468999 394.524655338 197.012089481 0.0000000001 := by
  apply ordinary_direct (by norm_num)
  apply cap_check 3 <;> norm_num [major,hiLog,loLog,series]

theorem dual_levels {n : ℕ} (large : 5000000000000 ≤ n) : AtLevel n 10 789.549468999 := by
  have p0 : AtLevel n 0 0 := by
    intro _ G _ _ S _
    simp
  have p1 : AtLevel n 1 1 := by
    intro _ G ht prop S hs
    simpa using fresh ht prop S (by omega)
  have p2 : AtLevel n 2 2.56218338 :=
    fixed_step (i := 0) large (by omega) (by norm_num) (by norm_num) fixed2 p1 p0
  have p3 : AtLevel n 3 5.664255 :=
    shared_step (i := 1) large (by omega) (by norm_num) (by norm_num) direct3 p2 p1
  have p4 : AtLevel n 4 11.839542316 :=
    fixed_step (i := 2) large (by omega) (by norm_num) (by norm_num) direct4 p3 p2
  have p5 : AtLevel n 5 24.187157911 :=
    fixed_step (i := 3) large (by omega) (by norm_num) (by norm_num) direct5 p4 p3
  have p6 : AtLevel n 6 48.876899809 :=
    fixed_step (i := 4) large (by omega) (by norm_num) (by norm_num) direct6 p5 p4
  have p7 : AtLevel n 7 98.255726705 :=
    fixed_step (i := 5) large (by omega) (by norm_num) (by norm_num) direct7 p6 p5
  have p8 : AtLevel n 8 197.012089481 :=
    fixed_step (i := 6) large (by omega) (by norm_num) (by norm_num) direct8 p7 p6
  have p9 : AtLevel n 9 394.524655338 :=
    fixed_step (i := 7) large (by omega) (by norm_num) (by norm_num) direct9 p8 p7
  have p10 : AtLevel n 10 789.549468999 :=
    fixed_step (i := 8) large (by omega) (by norm_num) (by norm_num) direct10 p9 p8
  exact p10

/-- Effective ten-level lower bound. -/
theorem schutte_dual (n : ℕ) (large : 5000000000000 ≤ n) :
    77153268*n*2^n ≤ 100000000*f n := by
  refine level_transfer (by decide : 1 ≤ 10) (by omega) (by norm_num) (by decide) (dual_levels large) ?_
  have hs : (5000000000000 : ℝ) ≤ n := by exact_mod_cast large
  norm_num
  linarith

theorem schutte_dual_eventually :
    ∀ᶠ n : ℕ in atTop, (77153268/100000000 : ℝ)*n*2^n ≤ (f n : ℝ) := by
  filter_upwards [eventually_ge_atTop 5000000000000] with n hn
  have z : (77153268 : ℝ)*n*2^n ≤ 100000000*(f n : ℝ) := by
    exact_mod_cast schutte_dual n hn
  linarith

end Erdos902
#print axioms Erdos902.direct3
#print axioms Erdos902.dual_levels
#print axioms Erdos902.schutte_dual
#print axioms Erdos902.schutte_dual_eventually
