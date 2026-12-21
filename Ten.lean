import Odd

/-! A finite ten-level certificate. The third level changes the second
radius on three subintervals. Every comparison allows the same slack. -/
namespace Erdos902
open Real

private lemma ordinary_fixed {a b c ε : ℝ} (hb : 0 ≤ b)
    (gap : log 2+ε < F a - F (a-b)) : FixedCut a b c ε := by
  intro x y z t L xa by' _ _ _ _ _ _ xy small ok
  have h : 0 ≤ L - F x + F (x-y) := ok.2.1
  linarith only [h,small,gap,loss_endpoint xy by' hb xa]

private lemma segment {a b c v r s ε l d : ℝ}
    (ha : 0 < a) (hl : 1 < l) (hr : 0 < r) (hs : 0 < s) (slope : a ≤ weight a r)
    (left : cost a b c v r s (log 2+ε) l < lineG a b c v l)
    (right : cost a b c v r s (log 2+ε) d < lineG a b c v d) :
    ∀ y, l ≤ y → y ≤ d → RadiusAt a b c v ε y :=
  fun _ h k => ⟨r,s,hr,hs,slope,interpolate hl h k (ha.le.trans slope) left right⟩

set_option maxRecDepth 14000
set_option maxHeartbeats 15000000

theorem fixed2 : FixedCut 2.56218338 1 0 0.0000000001 := by
  apply ordinary_fixed (by norm_num)
  apply cap_check 15 <;> norm_num [major,hiLog,loLog,series]

private theorem piece3_0 : ∀ y : ℝ, 2.56218338 ≤ y → y ≤ 2.566 →
    RadiusAt 5.664203 2.56218338 1 2.566812 0.0000000001 y := by
  apply segment (r := 0.0316363) (s := 0.02189904)
  all_goals try solve | norm_num [weight]
  · apply end_check 11 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 11 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

private theorem piece3_1 : ∀ y : ℝ, 2.566 ≤ y → y ≤ 2.5676 →
    RadiusAt 5.664203 2.56218338 1 2.566812 0.0000000001 y := by
  apply segment (r := 0.0316363) (s := 0.02037629)
  all_goals try solve | norm_num [weight]
  · apply end_check 11 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 11 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

private theorem piece3_2 : ∀ y : ℝ, 2.5676 ≤ y → y ≤ 2.569954 →
    RadiusAt 5.664203 2.56218338 1 2.566812 0.0000000001 y := by
  apply segment (r := 0.0316363) (s := 0.01884336)
  all_goals try solve | norm_num [weight]
  · apply end_check 11 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 11 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

theorem fixed3 : FixedCut 5.664203 2.56218338 1 0.0000000001 := by
  apply piecewise_cut (d := 2.569954) (v := 2.566812)
  all_goals try solve | norm_num
  · apply cap_check 11 <;> norm_num [major,hiLog,loLog,series]
  · intro y hy hd
    rcases le_total y 2.566 with h|h
    · exact piece3_0 y hy h
    rcases le_total y 2.5676 with g|g
    · exact piece3_1 y h g
    exact piece3_2 y g hd

theorem fixed4 : FixedCut 11.83943841 5.664203 2.56218338 0.0000000001 := by
  apply ordinary_fixed (by norm_num)
  apply cap_check 5 <;> norm_num [major,hiLog,loLog,series]

private theorem piece5_0 : ∀ y : ℝ, 11.83943841 ≤ y → y ≤ 11.840836049 →
    RadiusAt 24.1869492 11.83943841 5.664203 11.840160453 0.0000000001 y := by
  apply segment (r := 0.005531493) (s := 0.005120624)
  all_goals try solve | norm_num [weight]
  · apply end_check 5 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 5 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

theorem fixed5 : FixedCut 24.1869492 11.83943841 5.664203 0.0000000001 := by
  apply piecewise_cut (d := 11.840836049) (v := 11.840160453)
  all_goals try solve | norm_num
  · apply cap_check 5 <;> norm_num [major,hiLog,loLog,series]
  · exact piece5_0

theorem fixed6 : FixedCut 48.8764824 24.1869492 11.83943841 0.0000000001 := by
  apply ordinary_fixed (by norm_num)
  apply cap_check 4 <;> norm_num [major,hiLog,loLog,series]

private theorem piece7_0 : ∀ y : ℝ, 48.8764824 ≤ y → y ≤ 48.876806614 →
    RadiusAt 98.2548889 48.8764824 24.1869492 48.876645768 0.0000000001 y := by
  apply segment (r := 0.001292825) (s := 0.00126969)
  all_goals try solve | norm_num [weight]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

theorem fixed7 : FixedCut 98.2548889 48.8764824 24.1869492 0.0000000001 := by
  apply piecewise_cut (d := 48.876806614) (v := 48.876645768)
  all_goals try solve | norm_num
  · apply cap_check 3 <;> norm_num [major,hiLog,loLog,series]
  · exact piece7_0

theorem fixed8 : FixedCut 197.01041386 98.2548889 48.8764824 0.0000000001 := by
  apply ordinary_fixed (by norm_num)
  apply cap_check 3 <;> norm_num [major,hiLog,loLog,series]

private theorem piece9_0 : ∀ y : ℝ, 197.01041386 ≤ y → y ≤ 197.010493488 →
    RadiusAt 394.5212972 197.01041386 98.2548889 197.010453773 0.0000000001 y := by
  apply segment (r := 0.000318111) (s := 0.000316677)
  all_goals try solve | norm_num [weight]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

theorem fixed9 : FixedCut 394.5212972 197.01041386 98.2548889 0.0000000001 := by
  apply piecewise_cut (d := 197.010493488) (v := 197.010453773)
  all_goals try solve | norm_num
  · apply cap_check 3 <;> norm_num [major,hiLog,loLog,series]
  · exact piece9_0

theorem fixed10 : FixedCut 789.54275266 394.5212972 197.01041386 0.0000000001 := by
  apply ordinary_fixed (by norm_num)
  apply cap_check 2 <;> norm_num [major,hiLog,loLog,series]

end Erdos902
#print axioms Erdos902.fixed2
#print axioms Erdos902.fixed3
#print axioms Erdos902.fixed4
#print axioms Erdos902.fixed5
#print axioms Erdos902.fixed6
#print axioms Erdos902.fixed7
#print axioms Erdos902.fixed8
#print axioms Erdos902.fixed9
#print axioms Erdos902.fixed10
