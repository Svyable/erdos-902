import Dual

open Filter Erdos902

-- Re-state the quantifiers independently of the internal profile and cut predicates.
example : ∀ᶠ n : ℕ in atTop,
    (7715233 / 10000000 : ℝ) * (n : ℝ) * (2 : ℝ)^n ≤ (Erdos902.f n : ℝ) :=
  Erdos902.schutte_lower

example : (7715233 / 10000000 : ℝ) - 1975099 / 2560000 = 81 / 320000000 := by
  norm_num

example (n : ℕ) (hn : 5000000000000 ≤ n) :
    7715261*n*2^n ≤ 10000000*Erdos902.f n :=
  Erdos902.schutte_effective n hn

example : ∀ᶠ n : ℕ in atTop,
    (7715261 / 10000000 : ℝ) * (n : ℝ) * (2 : ℝ)^n ≤ (Erdos902.f n : ℝ) :=
  Erdos902.schutte_ten

example : (7715261 / 10000000 : ℝ) - 1975099 / 2560000 = 977 / 320000000 := by
  norm_num

example (n : ℕ) (hn : 5000000000000 ≤ n) :
    77153268*n*2^n ≤ 100000000*Erdos902.f n :=
  Erdos902.schutte_dual n hn

example : ∀ᶠ n : ℕ in atTop,
    (77153268 / 100000000 : ℝ) * (n : ℝ) * (2 : ℝ)^n ≤ (Erdos902.f n : ℝ) :=
  Erdos902.schutte_dual_eventually

example : (77153268 / 100000000 : ℝ) - 1975099 / 2560000 = 0.000009633125 := by
  norm_num
