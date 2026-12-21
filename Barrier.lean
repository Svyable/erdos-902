import Shared
namespace Erdos902
open Real

private theorem ent_box {m k : ℝ} (hk : 0 < k) (hm : k < m) (n : ℕ) :
    k*loLog m k n+(m-k)*loLog m (m-k) n ≤ ent m k ∧
    ent m k ≤ k*hiLog m k n+(m-k)*hiLog m (m-k) n := by
  have p := sub_pos.mpr hm
  have mp := hk.trans hm
  have h := log_box hm.le hk n
  have g := log_box (by linarith : m-k ≤ m) p n
  have eq : ent m k = k*log (m/k)+(m-k)*log (m/(m-k)) := by
    rw [log_div mp.ne' hk.ne',log_div mp.ne' p.ne']
    unfold ent mass
    ring
  rw [eq]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 hk.le) (mul_le_mul_of_nonneg_left g.1 p.le),
    add_le_add (mul_le_mul_of_nonneg_left h.2 hk.le) (mul_le_mul_of_nonneg_left g.2 p.le)⟩

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

private lemma estimate0 : ent 5.66427 1 ≤ 2.640197022 := by
  have h := (ent_box (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 5.66427) 36).2
  exact h.trans (by norm_num [hiLog,series])

private lemma estimate1 : ent 2.56682222 1 ≤ 1.71608208 := by
  have h := (ent_box (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2.56682222) 16).2
  exact h.trans (by norm_num [hiLog,series])

private lemma estimate2 : 1.025371138 ≤ ent 1.56682222 1 := by
  have h := (ent_box (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 1.56682222) 24).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma estimate3 : 1.241568353 ≤ ent 2.56218338 0.483909123 := by
  have h := (ent_box (by norm_num : (0:ℝ) < 0.483909123) (by norm_num : (0.483909123:ℝ) < 2.56218338) 34).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma estimate4 : 1.396192494 ≤ ent 3.10208662 0.516090877 := by
  have h := (ent_box (by norm_num : (0:ℝ) < 0.516090877) (by norm_num : (0.516090877:ℝ) < 3.10208662) 40).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma estimate5 : 0.966854341 ≤ ent 1.56218338 0.483909123 := by
  have h := (ent_box (by norm_num : (0:ℝ) < 0.483909123) (by norm_num : (0.483909123:ℝ) < 1.56218338) 24).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma estimate6 : 0.980195565 ≤ ent 1.5352644 0.516090877 := by
  have h := (ent_box (by norm_num : (0:ℝ) < 0.516090877) (by norm_num : (0.516090877:ℝ) < 1.5352644) 21).1
  exact le_trans (by norm_num [loLog,series]) h

/-- A feasible point of the two-count relaxation, with zero error.
No tournament realization is asserted. -/
theorem shared_feasible : Shared 5.66427 2.56682222 2.56218338 1 (log 2) := by
  have l : (0.69314718:ℝ) ≤ log 2 := by
    have h := (log_box (show (1:ℝ) ≤ 2 by norm_num) (by norm_num) 12).1
    rw [div_one] at h
    exact le_trans (by norm_num [loLog,series]) h
  have one : ent 5.66427 1 + ent 2.56682222 1 ≤ log 2 +
      ent 2.56218338 0.483909123 + ent (5.66427-2.56218338) (1-0.483909123) +
      ent (2.56682222-1) 1 := by
    rw [show (5.66427:ℝ)-2.56218338 = 3.10208662 by norm_num,
      show (1:ℝ)-0.483909123 = 0.516090877 by norm_num,
      show (2.56682222:ℝ)-1 = 1.56682222 by norm_num]
    linarith only [l,estimate0,estimate1,estimate2,estimate3,estimate4]
  have two : ent 5.66427 1 ≤ log 2 + ent (2.56218338-1) 0.483909123 +
      ent (5.66427-2.56682222-(2.56218338-1)) (1-0.483909123) := by
    rw [show (5.66427:ℝ)-2.56682222-(2.56218338-1) = 1.5352644 by norm_num,
      show (2.56218338:ℝ)-1 = 1.56218338 by norm_num,
      show (1:ℝ)-0.483909123 = 0.516090877 by norm_num]
    linarith only [l,estimate0,estimate5,estimate6]
  refine ⟨?_,0.483909123,by norm_num,by norm_num,by norm_num,by norm_num,one,two⟩
  exact compatible_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one two

/-- The obstruction is to this scalar method at fixed inputs. -/
theorem shared_ceiling {a ε : ℝ} (ha : 5.66427 ≤ a) (he : 0 ≤ ε) :
    ¬ SharedCut a 2.56218338 1 ε := by
  intro cut
  exact cut _ _ _ _ _ ha (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) shared_feasible

end Erdos902
#print axioms Erdos902.shared_feasible
#print axioms Erdos902.shared_ceiling
