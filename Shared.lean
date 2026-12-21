import Effective
namespace Erdos902
open Real
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private lemma cell_part {m u p : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hp : 0 < p) :
    u*log m - mass u ≤ u*log (1/p) + m*p-u := by
  rcases hu.eq_or_lt with h|h
  · rw [← h]
    simp [mass, (mul_pos hm hp).le]
  have t := log_le_sub_one_of_pos (div_pos (mul_pos hm hp) h)
  rw [log_div (mul_pos hm hp).ne' h.ne',log_mul hm.ne' hp.ne'] at t
  have z := mul_le_mul_of_nonneg_left t h.le
  rw [mul_sub u (m*p/u),mul_div_cancel₀ _ h.ne'] at z
  rw [one_div,log_inv]
  unfold mass
  linarith

/-- Affine entropy bound valid even on empty cells. -/
theorem cell_support {m u p A B : ℝ} (hu : 0 ≤ u) (h : u ≤ m)
    (hp : 0 < p) (hq : 0 < 1-p)
    (a : log (1/p) ≤ A) (b : log (1/(1-p)) ≤ B) :
    ent m u ≤ u*A+(m-u)*B := by
  rcases (hu.trans h).eq_or_lt with zero|pos
  · have e : u = 0 := by linarith
    rw [← zero,e]
    simp [ent,mass]
  unfold ent
  have l := cell_part pos hu hp
  have r := cell_part pos (sub_nonneg.mpr h) hq
  unfold mass at *
  linarith only [l,r,mul_le_mul_of_nonneg_left a hu,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)]

private lemma log_up {p : ℝ} {k : ℕ} (hp : 0 < p) (h : 2^k*p ≤ 1) (n : ℕ) :
    log (1/p) ≤ k*hiLog 2 1 12 + hiLog 1 (2^k*p) n := by
  have l := (log_box (show (1:ℝ) ≤ 2 by norm_num) (by norm_num) 12).2
  rw [div_one] at l
  have r := (log_box h (by positivity) n).2
  rw [log_div one_ne_zero (by positivity),log_mul (by positivity) hp.ne',log_pow] at r
  rw [log_div one_ne_zero hp.ne']
  linarith only [r,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) k)]

private lemma cell0 {m u : ℝ} (hu : 0 ≤ u) (h : u ≤ m) :
    ent m u ≤ u*1.6667140512+(m-u)*0.209322816 := by
  apply cell_support (p := 0.1888666533) hu h (by norm_num) (by norm_num)
  · exact (log_up (p := 0.1888666533) (k := 2) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])
  · exact (log_up (p := 1-0.1888666533) (k := 0) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])

private lemma cell1 {m u : ℝ} (hu : 0 ≤ u) (h : u ≤ m) :
    ent m u ≤ u*1.7935462006+(m-u)*0.1819645935 := by
  apply cell_support (p := 0.166369144) hu h (by norm_num) (by norm_num)
  · exact (log_up (p := 0.166369144) (k := 2) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])
  · exact (log_up (p := 1-0.166369144) (k := 0) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])

private lemma cell2 {m u : ℝ} (hu : 0 ≤ u) (h : u ≤ m) :
    ent m u ≤ u*1.1719387188+(m-u)*0.3707243333 := by
  apply cell_support (p := 0.30976581) hu h (by norm_num) (by norm_num)
  · exact (log_up (p := 0.30976581) (k := 1) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])
  · exact (log_up (p := 1-0.30976581) (k := 0) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])

private lemma cell3 {m u : ℝ} (hu : 0 ≤ u) (h : u ≤ m) :
    ent m u ≤ u*1.0901703374+(m-u)*0.4097129602 := by
  apply cell_support (p := 0.3361592284) hu h (by norm_num) (by norm_num)
  · exact (log_up (p := 0.3361592284) (k := 1) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])
  · exact (log_up (p := 1-0.3361592284) (k := 0) (by norm_num) (by norm_num) 12).trans (by norm_num [hiLog,series])

private lemma base_log : log 2 ≤ 0.693147181 := by
  have h := (log_box (show (1:ℝ) ≤ 2 by norm_num) (by norm_num) 12).2
  rw [div_one] at h
  exact h.trans (by norm_num [hiLog,series])

private lemma base_F : 2.640194106 ≤ F 5.664255 := by
  have l := (log_box (show (1:ℝ) ≤ 2 by norm_num) (by norm_num) 12).1
  rw [div_one] at l
  have m := (log_box (show (4:ℝ) ≤ 5.664255 by norm_num) (by norm_num) 10).1
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,log_pow] at m
  have r := (log_box (show (5.664255:ℝ)-1 ≤ 5.664255 by norm_num) (by norm_num) 7).1
  rw [expand_F (by norm_num : (1:ℝ) < 5.664255)]
  unfold slopeF
  norm_num [loLog,series] at l m r
  linarith

private lemma loss_line {y t L : ℝ} (lo : 2.56218338 ≤ y) (hi : y ≤ 2.5701)
    (ct : 1 ≤ t) (yt : 1 ≤ y-t) (small : L ≤ log 2+0.0000000001) :
    L-F y+F (y-t) ≤ 0.00001215 + 0.522973*(y-2.56218338) - (t-1) := by
  have top := support_F (show (1:ℝ) < 1.56682 by norm_num) yt
  have sl : 1 ≤ slopeF 1.56682 := by
    exact le_trans (by norm_num [loLog,series] : (1:ℝ) ≤ loLog 1.56682 (1.56682-1) 6)
      (log_box (by norm_num) (by norm_num) 6).1
  have left : log 2+0.0000000001-F 2.56218338+F 1.56682+
      slopeF 1.56682*(2.56218338-2.56682) ≤ 0.00001215 := by
    refine le_trans (major_le 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    norm_num [major,hiLog,loLog,series]
  have right : log 2+0.0000000001-F 2.5701+F 1.56682+
      slopeF 1.56682*(2.5701-2.56682) ≤ 0.00001215+0.522973*(2.5701-2.56218338) := by
    refine le_trans (major_le 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
    norm_num [major,hiLog,loLog,series]
  have debt := mul_le_mul_of_nonneg_right sl (sub_nonneg.mpr ct)
  have y1 : 1 < y := by linarith
  rcases le_total (slopeF 1.56682-0.522973) (slopeF y) with h|h
  · linarith only [top,small,left,debt,support_F y1 (by norm_num : (1:ℝ) ≤ 2.56218338),
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr lo)]
  · linarith only [top,small,right,debt,support_F y1 (by norm_num : (1:ℝ) ≤ 2.5701),
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hi)]

theorem shared_three {x y z t L : ℝ} (xa : x ≤ 5.664255)
    (by' : 2.56218338 ≤ y) (bz : 2.56218338 ≤ z) (ct : 1 ≤ t)
    (yt : 1 ≤ y-t) (xy : 1 ≤ x-y) (small : L ≤ log 2+0.0000000001) :
    ¬ Shared x y z t L := by
  rintro ⟨ok,u,hu,hu1,uz,rest,one,two⟩
  have B : 0 ≤ L-F x+F (x-y) := ok.2.1
  have low : 5.5 ≤ x := by
    by_contra! h
    have k : log 2+0.0000000001 < F 5.5 - F (5.5-2.56218338) := by
      apply cap_check 8 <;> norm_num [major,hiLog,loLog,series]
    linarith only [k,B,small,loss_endpoint xy by' (by norm_num) h.le]
  have hi : y ≤ 2.5701 := by
    by_contra! h
    have k : log 2+0.0000000001 < F 5.664255 - F (5.664255-2.5701) := by
      apply cap_check 8 <;> norm_num [major,hiLog,loLog,series]
    linarith only [k,B,small,loss_endpoint xy h.le (by norm_num) xa]
  have sl : slopeF x ≤ 0.21 := by
    apply le_trans (slope_anti (by norm_num : (1:ℝ) < 5.5) low)
    exact (log_box (show (5.5:ℝ)-1 ≤ 5.5 by norm_num) (by norm_num) 5).2.trans
      (by norm_num [hiLog,series])
  have fx : 2.640194106 - 0.21*(5.664255-x) ≤ F x := by
    linarith only [base_F,support_F (by linarith : 1 < x) (by norm_num : (1:ℝ) ≤ 5.664255),
      mul_le_mul_of_nonneg_right sl (sub_nonneg.mpr xa)]
  have j := loss_line by' hi ct yt small
  have h0 := cell0 hu (by linarith : u ≤ z)
  have h1 := cell1 (sub_nonneg.mpr hu1) (by linarith : 1-u ≤ x-z)
  have h2 := cell2 hu uz
  have h3 := cell3 (sub_nonneg.mpr hu1) rest
  unfold F at fx j
  have joint := add_le_add (mul_le_mul_of_nonneg_left one (by norm_num : (0:ℝ) ≤ 0.783176)) two
  linarith only [joint,h0,h1,h2,h3,j,fx,base_log,small,xa,by',hi,bz,ct,hu,hu1]

end Erdos902
#print axioms Erdos902.cell_support
#print axioms Erdos902.shared_three
