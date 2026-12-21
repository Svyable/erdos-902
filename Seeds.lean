import Independent
namespace Erdos902
open Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 14000

/- Range reduction keeps the series short even for a sparse marked cell. -/
private lemma enclosure {m u : ℝ} (k : ℕ) (hu : 0 < u) (hm : u < m)
    (scale : 2^k*u ≤ m) :
    u*(k*loLog 2 1 9 + loLog m (2^k*u) 9)+(m-u)*loLog m (m-u) 12 ≤ ent m u ∧
    ent m u ≤ u*(k*hiLog 2 1 9 + hiLog m (2^k*u) 9)+(m-u)*hiLog m (m-u) 12 := by
  have p := sub_pos.mpr hm
  have mp := hu.trans hm
  have a := log_box (by norm_num : (1:ℝ) ≤ 2) (by norm_num) 9
  rw [div_one] at a
  have b := log_box scale (by positivity) 9
  have c := log_box (by linarith : m-u ≤ m) p 12
  have eq : ent m u = u*((k:ℝ)*log 2 + log (m/(2^k*u)))+(m-u)*log (m/(m-u)) := by
    rw [log_div mp.ne' (by positivity),log_mul (by positivity) hu.ne',log_pow,
      log_div mp.ne' p.ne']
    unfold ent mass
    ring
  rw [eq]
  have kn := Nat.cast_nonneg (α := ℝ) k
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left a.1 kn) b.1) hu.le)
    (mul_le_mul_of_nonneg_left c.1 p.le),
    add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left a.2 kn) b.2) hu.le)
    (mul_le_mul_of_nonneg_left c.2 p.le)⟩

private lemma log2_floor : (0.693147:ℝ) ≤ log 2 := by
  have h := (log_box (by norm_num : (1:ℝ) ≤ 2) (by norm_num) 9).1
  rw [div_one] at h
  exact le_trans (by norm_num [loLog,series]) h

private lemma e0_0 : ent 2.565 1 ≤ 1.715184 := by
  have h := (enclosure 1 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 2.565) (by norm_num)).2
  exact h.trans (by norm_num [hiLog,series])

private lemma e0_1 : ent 1 1 = 0 := by norm_num [ent,mass]

private lemma e0_2 : 0.65399 ≤ ent 1 0.639 := by
  have h := (enclosure 0 (by norm_num : (0:ℝ) < 0.639)
    (by norm_num : (0.639:ℝ) < 1) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e0_3 : 0.845233 ≤ ent (2.565-1) (1-0.639) := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < (1-0.639))
    (by norm_num : ((1-0.639):ℝ) < (2.565-1)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e0_4 : ent (1-0) 1 = 0 := by norm_num [ent,mass]

private lemma e0_5 : 0.65399 ≤ ent (1-0) 0.639 := by
  have h := (enclosure 0 (by norm_num : (0:ℝ) < 0.639)
    (by norm_num : (0.639:ℝ) < (1-0)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e0_6 : 0.369524 ≤ ent (2.565-1-(1-0)) (1-0.639) := by
  have h := (enclosure 0 (by norm_num : (0:ℝ) < (1-0.639))
    (by norm_num : ((1-0.639):ℝ) < (2.565-1-(1-0))) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

theorem seed2 : Shared 2.565 1 1 0 (log 2) := by
  have one : ent 2.565 1 + ent 1 1 ≤ log 2 + ent 1 0.639 +
      ent (2.565-1) (1-0.639) + ent (1-0) 1 := by
    linarith only [log2_floor,e0_0,e0_1,e0_2,e0_3,e0_4]
  have two : ent 2.565 1 ≤ log 2 + ent (1-0) 0.639 +
      ent (2.565-1-(1-0)) (1-0.639) := by
    linarith only [log2_floor,e0_0,e0_5,e0_6]
  refine ⟨?_,0.639,by norm_num,by norm_num,by norm_num,by norm_num,one,two⟩
  exact compatible_of_counts (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one two

private lemma e1_0 : ent 5.69 1 ≤ 2.645184 := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 5.69) (by norm_num)).2
  exact h.trans (by norm_num [hiLog,series])

private lemma e1_1 : ent 2.565 1 ≤ 1.715184 := by
  have h := (enclosure 1 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 2.565) (by norm_num)).2
  exact h.trans (by norm_num [hiLog,series])

private lemma e1_2 : 1.202578 ≤ ent 2.565 0.4574 := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < 0.4574)
    (by norm_num : (0.4574:ℝ) < 2.565) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e1_3 : 1.442495 ≤ ent (5.69-2.565) (1-0.4574) := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < (1-0.4574))
    (by norm_num : ((1-0.4574):ℝ) < (5.69-2.565)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e1_4 : 1.023515 ≤ ent (2.565-1) 1 := by
  have h := (enclosure 0 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < (2.565-1)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e1_5 : 0.945525 ≤ ent (2.565-1) 0.4574 := by
  have h := (enclosure 1 (by norm_num : (0:ℝ) < 0.4574)
    (by norm_num : (0.4574:ℝ) < (2.565-1)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e1_6 : 1.007894 ≤ ent (5.69-2.565-(2.565-1)) (1-0.4574) := by
  have h := (enclosure 1 (by norm_num : (0:ℝ) < (1-0.4574))
    (by norm_num : ((1-0.4574):ℝ) < (5.69-2.565-(2.565-1))) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

theorem seed3 : Shared 5.69 2.565 2.565 1 (log 2) := by
  have one : ent 5.69 1 + ent 2.565 1 ≤ log 2 + ent 2.565 0.4574 +
      ent (5.69-2.565) (1-0.4574) + ent (2.565-1) 1 := by
    linarith only [log2_floor,e1_0,e1_1,e1_2,e1_3,e1_4]
  have two : ent 5.69 1 ≤ log 2 + ent (2.565-1) 0.4574 +
      ent (5.69-2.565-(2.565-1)) (1-0.4574) := by
    linarith only [log2_floor,e1_0,e1_5,e1_6]
  refine ⟨?_,0.4574,by norm_num,by norm_num,by norm_num,by norm_num,one,two⟩
  exact compatible_of_counts (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one two

private lemma e2_0 : ent 11.9 1 ≤ 3.433294 := by
  have h := (enclosure 3 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 11.9) (by norm_num)).2
  exact h.trans (by norm_num [hiLog,series])

private lemma e2_1 : ent 5.69 1 ≤ 2.645184 := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 5.69) (by norm_num)).2
  exact h.trans (by norm_num [hiLog,series])

private lemma e2_2 : 1.700762 ≤ ent 5.69 0.5032 := by
  have h := (enclosure 3 (by norm_num : (0:ℝ) < 0.5032)
    (by norm_num : (0.5032:ℝ) < 5.69) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e2_3 : 1.731156 ≤ ent (11.9-5.69) (1-0.5032) := by
  have h := (enclosure 3 (by norm_num : (0:ℝ) < (1-0.5032))
    (by norm_num : ((1-0.5032):ℝ) < (11.9-5.69)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e2_4 : 1.958966 ≤ ent (5.69-2.565) 1 := by
  have h := (enclosure 1 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < (5.69-2.565)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e2_5 : 1.379261 ≤ ent (5.69-2.565) 0.5032 := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < 0.5032)
    (by norm_num : (0.5032:ℝ) < (5.69-2.565)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e2_6 : 1.361674 ≤ ent (11.9-5.69-(5.69-2.565)) (1-0.5032) := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < (1-0.5032))
    (by norm_num : ((1-0.5032):ℝ) < (11.9-5.69-(5.69-2.565))) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

theorem seed4 : Shared 11.9 5.69 5.69 2.565 (log 2) := by
  have one : ent 11.9 1 + ent 5.69 1 ≤ log 2 + ent 5.69 0.5032 +
      ent (11.9-5.69) (1-0.5032) + ent (5.69-2.565) 1 := by
    linarith only [log2_floor,e2_0,e2_1,e2_2,e2_3,e2_4]
  have two : ent 11.9 1 ≤ log 2 + ent (5.69-2.565) 0.5032 +
      ent (11.9-5.69-(5.69-2.565)) (1-0.5032) := by
    linarith only [log2_floor,e2_0,e2_5,e2_6]
  refine ⟨?_,0.5032,by norm_num,by norm_num,by norm_num,by norm_num,one,two⟩
  exact compatible_of_counts (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one two

private lemma e3_0 : ent 24.45 1 ≤ 4.175897 := by
  have h := (enclosure 4 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 24.45) (by norm_num)).2
  exact h.trans (by norm_num [hiLog,series])

private lemma e3_1 : ent 11.9 1 ≤ 3.433294 := by
  have h := (enclosure 3 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 11.9) (by norm_num)).2
  exact h.trans (by norm_num [hiLog,series])

private lemma e3_2 : 2.032415 ≤ ent 11.9 0.4867 := by
  have h := (enclosure 4 (by norm_num : (0:ℝ) < 0.4867)
    (by norm_num : (0.4867:ℝ) < 11.9) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e3_3 : 2.143478 ≤ ent (24.45-11.9) (1-0.4867) := by
  have h := (enclosure 4 (by norm_num : (0:ℝ) < (1-0.4867))
    (by norm_num : ((1-0.4867):ℝ) < (24.45-11.9)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e3_4 : 2.740937 ≤ ent (11.9-5.69) 1 := by
  have h := (enclosure 2 (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < (11.9-5.69)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e3_5 : 1.706376 ≤ ent (11.9-5.69) 0.4867 := by
  have h := (enclosure 3 (by norm_num : (0:ℝ) < 0.4867)
    (by norm_num : (0.4867:ℝ) < (11.9-5.69)) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

private lemma e3_6 : 1.782255 ≤ ent (24.45-11.9-(11.9-5.69)) (1-0.4867) := by
  have h := (enclosure 3 (by norm_num : (0:ℝ) < (1-0.4867))
    (by norm_num : ((1-0.4867):ℝ) < (24.45-11.9-(11.9-5.69))) (by norm_num)).1
  exact le_trans (by norm_num [loLog,series]) h

theorem seed5 : Shared 24.45 11.9 11.9 5.69 (log 2) := by
  have one : ent 24.45 1 + ent 11.9 1 ≤ log 2 + ent 11.9 0.4867 +
      ent (24.45-11.9) (1-0.4867) + ent (11.9-5.69) 1 := by
    linarith only [log2_floor,e3_0,e3_1,e3_2,e3_3,e3_4]
  have two : ent 24.45 1 ≤ log 2 + ent (11.9-5.69) 0.4867 +
      ent (24.45-11.9-(11.9-5.69)) (1-0.4867) := by
    linarith only [log2_floor,e3_0,e3_5,e3_6]
  refine ⟨?_,0.4867,by norm_num,by norm_num,by norm_num,by norm_num,one,two⟩
  exact compatible_of_counts (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one two

end Erdos902
#print axioms Erdos902.seed2
#print axioms Erdos902.seed3
#print axioms Erdos902.seed4
#print axioms Erdos902.seed5
