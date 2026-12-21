import Odd

open Filter Erdos902

-- Re-state the quantifiers independently of the internal profile and cut predicates.
example : ∀ᶠ n : ℕ in atTop,
    (7715233 / 10000000 : ℝ) * (n : ℝ) * (2 : ℝ)^n ≤ (Erdos902.f n : ℝ) :=
  Erdos902.schutte_lower

example : (7715233 / 10000000 : ℝ) - 1975099 / 2560000 = 81 / 320000000 := by
  norm_num
