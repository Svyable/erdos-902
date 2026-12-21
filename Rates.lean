import Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

namespace Erdos902
open Real Set

noncomputable def F (x : ℝ) := ent x 1
noncomputable def slopeF (x : ℝ) := log (x/(x-1))

lemma continuous_F : Continuous F := by
  unfold F ent mass
  exact (continuous_mul_log.sub continuous_const).sub
    (continuous_mul_log.comp (continuous_id'.sub continuous_const))

lemma deriv_F {x : ℝ} (hx : 1 < x) : HasDerivAt F (slopeF x) x := by
  have xp : 0 < x := by linarith
  have p := sub_pos.mpr hx
  have d := ((hasDerivAt_mul_log xp.ne').sub_const (mass 1)).sub
    ((hasDerivAt_mul_log p.ne').comp x ((hasDerivAt_id' x).sub_const 1))
  rw [show slopeF x = log x+1-(log (x-1)+1)*1 by
    unfold slopeF; rw [log_div xp.ne' p.ne']; ring]
  exact d

lemma slope_anti {x y : ℝ} (hx : 1 < x) (h : x ≤ y) : slopeF y ≤ slopeF x := by
  have hy : 1 < y := hx.trans_le h
  have a := sub_pos.mpr hx
  have b := sub_pos.mpr hy
  apply log_le_log (div_pos (by linarith) b)
  rw [div_le_div_iff₀ b a]
  linarith

lemma mono_F : MonotoneOn F (Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) continuous_F.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    exact (deriv_F hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    rw [(deriv_F hx).deriv]
    exact log_nonneg ((one_le_div (sub_pos.mpr hx)).mpr (by linarith))

lemma loss_anti {b : ℝ} (hb : 0 ≤ b) :
    AntitoneOn (fun x => F x - F (x-b)) (Ici (b+1)) := by
  have diff (x : ℝ) (hx : x ∈ interior (Ici (b+1))) :
      HasDerivAt (fun v => F v - F (v-b)) (slopeF x - slopeF (x-b)) x := by
    rw [interior_Ici,mem_Ioi] at hx
    have l := deriv_F (by linarith : 1 < x)
    have r := (deriv_F (by linarith : 1 < x-b)).comp x ((hasDerivAt_id' x).sub_const b)
    rw [mul_one] at r
    exact l.sub r
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) (by
    exact (continuous_F.sub (continuous_F.comp (continuous_id'.sub continuous_const))).continuousOn)
    (fun x hx => (diff x hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(diff x hx).deriv,sub_nonpos]
  rw [interior_Ici,mem_Ioi] at hx
  exact slope_anti (by linarith) (by linarith)

/-- Move the population up and the marked pool down to the test point. -/
theorem loss_endpoint {x y a b : ℝ} (h : 1 ≤ x-y) (by' : b ≤ y)
    (hb : 0 ≤ b) (xa : x ≤ a) : F a - F (a-b) ≤ F x - F (x-y) := by
  have l := loss_anti hb (show x ∈ Ici (b+1) by rw [mem_Ici]; linarith)
    (show a ∈ Ici (b+1) by rw [mem_Ici]; linarith) xa
  have r := mono_F (show x-y ∈ Ici 1 from h) (show x-b ∈ Ici 1 by rw [mem_Ici]; linarith)
    (by linarith)
  exact l.trans (sub_le_sub_left r _)

noncomputable def series (v : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => series v n + v^(2*n+1)/(2*(n : ℝ)+1)

noncomputable def loLog (x y : ℝ) (n : ℕ) := 2 * series ((x-y)/(x+y)) n
noncomputable def hiLog (x y : ℝ) (n : ℕ) :=
  let v := (x-y)/(x+y)
  2 * (series v n + v^(2*n+1)/(1-v^2))

lemma log_box {x y : ℝ} (h : y ≤ x) (hy : 0 < y) (n : ℕ) :
    loLog x y n ≤ log (x/y) ∧ log (x/y) ≤ hiLog x y n := by
  have hx := hy.trans_le h
  let v := (x-y)/(x+y)
  have p : 0 ≤ v := div_nonneg (sub_nonneg.mpr h) (by positivity)
  have q : v < 1 := (div_lt_one (by positivity : 0 < x+y)).mpr (by linarith)
  have e : (1+v)/(1-v) = x/y := by
    rw [div_eq_div_iff (sub_pos.mpr q).ne' hy.ne']
    unfold v
    field_simp
    ring
  have s (k : ℕ) : ∑ i ∈ Finset.range k, v^(2*i+1)/(2*(i : ℝ)+1) = series v k := by
    induction k with
    | zero => simp [series]
    | succ k ih => rw [Finset.sum_range_succ,ih,series]
  have l := sum_range_le_log_div p q n
  have u := log_div_le_sum_range_add p q n
  rw [s,e] at l u
  change 2 * series v n ≤ _ ∧ _ ≤ 2 * (series v n + v^(2*n+1)/(1-v^2))
  constructor <;> linarith only [l,u]

lemma expand_F {x : ℝ} (h : 1 < x) :
    F x = log x + (x-1)*slopeF x := by
  unfold F ent mass slopeF
  rw [log_one, log_div (by linarith : x ≠ 0) (sub_pos.mpr h).ne']
  ring

lemma loss_test {a b : ℝ} (n : ℕ) (ha : 1 < a) (hd : 1 < a-b)
    (h : a ≤ 2*(a-b))
    (gap : hiLog (2*(a-b)) a n + (a-b-1)*hiLog (a-b) (a-b-1) n <
      (a-1)*loLog a (a-1) n) :
    log 2 < F a - F (a-b) := by
  have pa := sub_pos.mpr ha
  have pd := sub_pos.mpr hd
  have l := mul_le_mul_of_nonneg_left
    (log_box (by linarith : a-1 ≤ a) pa n).1 pa.le
  have u := mul_le_mul_of_nonneg_left
    (log_box (by linarith : a-b-1 ≤ a-b) pd n).2 pd.le
  have k := (log_box h (by linarith) n).2
  rw [log_div (by linarith : 2*(a-b) ≠ 0) (by linarith : a ≠ 0),
    log_mul (by norm_num) (by linarith : a-b ≠ 0)] at k
  rw [expand_F ha,expand_F hd]
  unfold slopeF
  linarith only [l,u,k,gap]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem gap2 : log 2 < F 2.562183 - F (2.562183-1) := by
  apply loss_test 11 <;> norm_num [loLog,hiLog,series]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem gap4 : log 2 < F 11.839412 - F (11.839412-5.66419) := by
  apply loss_test 4 <;> norm_num [loLog,hiLog,series]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem gap6 : log 2 < F 48.87636 - F (48.87636-24.18689) := by
  apply loss_test 3 <;> norm_num [loLog,hiLog,series]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem gap8 : log 2 < F 197.00990 - F (197.00990-98.25464) := by
  apply loss_test 2 <;> norm_num [loLog,hiLog,series]

end Erdos902
#print axioms Erdos902.loss_endpoint
#print axioms Erdos902.gap2
#print axioms Erdos902.gap4
#print axioms Erdos902.gap6
#print axioms Erdos902.gap8

namespace Erdos902
open Real Set

private lemma mean_F {x y : ℝ} (hx : 1 ≤ x) (xy : x < y) :
    ∃ w ∈ Ioo x y, slopeF w * (y-x) = F y - F x := by
  obtain ⟨w,hw,h⟩ := exists_hasDerivAt_eq_slope F slopeF xy continuous_F.continuousOn
    (fun _ h => deriv_F (hx.trans_lt h.1))
  exact ⟨w,hw,(eq_div_iff (sub_pos.mpr xy).ne').mp h⟩

lemma support_F {x y : ℝ} (hx : 1 < x) (hy : 1 ≤ y) :
    F y ≤ F x + slopeF x*(y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨w,hw,e⟩ := mean_F hx.le h
    linarith only [e,mul_le_mul_of_nonneg_right (slope_anti hx hw.1.le) (sub_pos.mpr h).le]
  · subst y; simp
  · obtain ⟨w,hw,e⟩ := mean_F hy h
    linarith only [e,mul_le_mul_of_nonneg_right
      (slope_anti (hy.trans_lt hw.1) hw.2.le) (sub_pos.mpr h).le]

lemma slope_bound {x a : ℝ} (hx : 1 < x) (ha : x ≤ a) : 1/a ≤ slopeF x := by
  have p := sub_pos.mpr hx
  have q : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at h
  unfold slopeF
  rw [log_div q.ne' p.ne']
  apply le_trans (one_div_le_one_div_of_le q ha)
  rw [sub_div,div_self q.ne'] at h
  linarith


end Erdos902
#print axioms Erdos902.support_F
#print axioms Erdos902.slope_bound
