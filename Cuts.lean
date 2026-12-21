import Steps
import Rates

namespace Erdos902
open Real

theorem ordinary_cut {a b c : ℝ} (hb : 0 ≤ b)
    (gap : log 2 < F a - F (a-b)) : Excludes a b c := by
  refine ⟨(F a - F (a-b) - log 2)/2,by linarith,?_⟩
  intro x y z t L xa by' _ _ _ _ _ _ xy small ok
  have h : 0 ≤ L - F x + F (x-y) := ok.2.1
  linarith only [h,small,gap,loss_endpoint xy by' hb xa]

/-- Only the three genuinely two-choice inequalities remain. -/
structure OddCuts : Prop where
  third : Excludes 5.66419 2.562183 1
  fifth : Excludes 24.18689 11.839412 5.66419
  seventh : Excludes 98.25464 48.87636 24.18689

theorem assemble (o : OddCuts) : SevenCuts :=
  ⟨ordinary_cut (by norm_num) gap2,o.third,ordinary_cut (by norm_num) gap4,
    o.fifth,ordinary_cut (by norm_num) gap6,o.seventh,ordinary_cut (by norm_num) gap8⟩

open Filter in
theorem gain_of_odd (o : OddCuts) :
    ∀ᶠ n : ℕ in atTop, (7715233/10000000 : ℝ)*n*2^n ≤ (f n : ℝ) :=
  gain_of_cuts (assemble o)

end Erdos902
#print axioms Erdos902.ordinary_cut
#print axioms Erdos902.assemble
#print axioms Erdos902.gain_of_odd
