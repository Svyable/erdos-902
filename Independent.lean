import Shared
namespace Erdos902
open Real
set_option maxHeartbeats 4000000

/-- The first term and geometric remainder in the log series give
two rational bounds for the non-logarithmic part of F. -/
private lemma remainder_bounds {m : ℝ} (h : 1 < m) :
    1 - 1/(2*m-1) ≤ (m-1)*slopeF m ∧ (m-1)*slopeF m ≤ 1 - 1/(2*m) := by
  have p : 0 < m-1 := by linarith
  have q : 0 < 2*m-1 := by linarith
  have r : 0 < m := by linarith
  obtain ⟨a,b⟩ := log_box (by linarith : m-1 ≤ m) p 1
  unfold slopeF
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a p.le)
    norm_num [loLog,series,show m-(m-1) = 1 by ring,show m+(m-1) = 2*m-1 by ring]
    <;> field_simp <;> ring
  · refine le_trans (mul_le_mul_of_nonneg_left b p.le) (le_of_eq ?_)
    have id : 1-(1/(2*m-1))^2 = 4*m*(m-1)/(2*m-1)^2 := by field_simp; ring
    have nz : 1-(1/(2*m-1))^2 ≠ 0 := by rw [id]; positivity
    have aux (v : ℝ) (hv : 1-v^2 ≠ 0) :
        2*(series v 1 + v^(2*1+1)/(1-v^2)) = 2*v/(1-v^2) := by
      norm_num [series]
      field_simp [hv]
      <;> ring
    unfold hiLog
    rw [show m-(m-1) = 1 by ring,show m+(m-1) = 2*m-1 by ring]
    change (m-1)*(2*(series (1/(2*m-1)) 1 + (1/(2*m-1))^(2*1+1)/(1-(1/(2*m-1))^2))) = _
    rw [aux _ nz,id]
    field_simp [q.ne']
    <;> ring

private lemma half_loss {m k : ℝ} (hm : 1 < m) (hk : 1 < k)
    (budget : 0 ≤ 2*k*(2*k-1)+2*m*(2*k-1)*(2*k-m)-4*k*m) :
    F m ≤ log 2 + F k := by
  have mp : 0 < m := by linarith
  have kp : 0 < k := by linarith
  have p : 0 < 2*k-1 := by linarith
  have l := log_le_sub_one_of_pos (div_pos mp (show 0 < 2*k by positivity))
  rw [log_div mp.ne' (by positivity),log_mul (by norm_num) kp.ne'] at l
  have r : m/(2*k)-1 - 1/(2*m) + 1/(2*k-1) ≤ 0 := by
    field_simp
    linarith only [budget]
  rw [expand_F hm,expand_F hk]
  linarith only [l,r,(remainder_bounds hm).2,(remainder_bounds hk).1]

private lemma split_ent {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ent (v*u) u = u * ent v 1 := by
  have h := ent_scale (v*u) u u hu
  rw [mul_div_cancel_right₀ _ hu.ne', div_self hu.ne'] at h
  exact h.symm

/-- Independence makes both entropy constraints collapse to one-cell losses. -/
theorem independent_shared {x b u : ℝ} (hb : 1 < b) (gap : 1 ≤ x-b)
    (hu : 0 < u) (hv : 0 < 1-u) (eq : x*u = b) (room : 1 ≤ b-b*u)
    (first : F b ≤ log 2 + F (b-b*u)) (second : F x ≤ log 2 + F (x-b)) :
    Shared x b b (b*u) (log 2) := by
  have id : (x-b)*u = b-b*u := by rw [sub_mul,eq]
  have rem : (x-b)*(1-u) = x-b-(b-b*u) := by rw [mul_sub,mul_one,id]
  have uz : u ≤ b-b*u := by nlinarith only [hv,room]
  have ur : 1-u ≤ x-b-(b-b*u) := by
    rw [← rem]
    exact le_mul_of_one_le_left hv.le gap
  have split (r : ℝ) : ent (r*u) u + ent (r*(1-u)) (1-u) = F r := by
    rw [split_ent hu,split_ent hv]
    unfold F
    ring
  have l := split x
  rw [show x*(1-u) = x-b by rw [mul_sub,mul_one,eq], eq] at l
  have r := split (x-b)
  rw [rem,id] at r
  unfold F at first second l r
  have one : ent x 1 + ent b 1 ≤ log 2 + ent b u + ent (x-b) (1-u) + ent (b-b*u) 1 := by
    linarith only [first,l]
  have two : ent x 1 ≤ log 2 + ent (b-b*u) u + ent (x-b-(b-b*u)) (1-u) := by
    linarith only [second,r]
  have h1 : u ≤ 1 := by linarith
  refine ⟨?_,u,hu.le,h1,uz,ur,one,two⟩
  exact compatible_of_counts (by linarith) (mul_nonneg (by linarith) hu.le) room
    hu.le h1 uz ur one two

/-- A feasible symmetric continuation at every scale, with zero error. -/
theorem independent_tail {b : ℝ} (h : 24 ≤ b) :
    let x := 2*b+1.15
    let t := b*(b/x)
    (b-1.15)/2 ≤ t ∧ 1 ≤ b-t ∧ Shared x b b t (log 2) := by
  intro x t
  have bp : 0 < b := by linarith
  have xp : 0 < x := by unfold x; linarith
  have low : (b-1.15)/2 ≤ t := by
    unfold t
    field_simp
    unfold x
    nlinarith
  have high : t ≤ b/2 := by
    unfold t
    field_simp
    unfold x
    nlinarith
  have room : 1 ≤ b-t := by linarith
  have v : 0 ≤ b-24 := by linarith
  refine ⟨low,room,independent_shared (by linarith) (by unfold x; linarith) (div_pos bp xp)
    (sub_pos.mpr ((div_lt_one xp).mpr (by unfold x; linarith))) (mul_div_cancel₀ _ xp.ne') room ?_ ?_⟩
  · apply half_loss (by linarith) (by change 1 < b-t; linarith)
    let w := b-24
    have wp : 0 ≤ w := v
    change 0 ≤ 2*(b-t)*(2*(b-t)-1)+2*b*(2*(b-t)-1)*(2*(b-t)-b)-4*(b-t)*b
    apply le_trans (show 0 ≤ 2*b*(120*w^3+7058*w^2+129515*w+701303)/(40*w+983)^2 by positivity)
    apply le_of_eq
    have e : 40*w+983 = 20*x := by unfold w x; ring
    rw [e]
    unfold t w
    field_simp
    unfold x
    ring
  · apply half_loss (by unfold x; linarith) (by unfold x; linarith)
    apply le_trans (show 0 ≤ (10400*(b-24)^2+508540*(b-24)+6216837)/2000 by positivity)
    apply le_of_eq
    unfold x
    ring

end Erdos902
#print axioms Erdos902.independent_shared
#print axioms Erdos902.independent_tail
