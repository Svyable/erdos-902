import Deficit
namespace Erdos902
open Real

private lemma linearize {M d A a : ℝ} (hm : 0 < M) (ha : 0 < a)
    (h : 2*M*d^2 ≤ (M-1)*A) :
    d ≤ ((M-1)*A/(2*M) + a^2)/(2*a) := by
  have sq : d^2 ≤ (M-1)*A/(2*M) := (le_div_iff₀ (by positivity : 0 < 2*M)).mpr
    (by rw [mul_comm]; exact h)
  apply (le_div_iff₀ (by positivity : 0 < 2*a)).mpr
  nlinarith only [sq,sq_nonneg (d-a)]

/-- Both marked-cell constraints with their shared parameter eliminated.
The radii can be chosen after seeing the population sizes. -/
def Compatible (x y z t L : ℝ) : Prop :=
  let A := L - ent y 1 + ent (y-t) 1
  let B := L - ent x 1 + ent (x-y) 1
  0 ≤ A ∧ 0 ≤ B ∧ ∀ a b : ℝ, 0 < a → 0 < b →
    z/x - (z-t)/(x-y) ≤ ((x-1)*A/(2*x) + a^2)/(2*a) +
      ((x-y-1)*B/(2*(x-y)) + b^2)/(2*b)

theorem compatible_of_counts {x y z t u L : ℝ}
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hnt : 1 ≤ y-t)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (huz : u ≤ z-t) (hr : 1-u ≤ x-y-(z-t))
    (one : ent x 1 + ent y 1 ≤ L + ent z u + ent (x-z) (1-u) + ent (y-t) 1)
    (two : ent x 1 ≤ L + ent (z-t) u + ent (x-y-(z-t)) (1-u)) :
    Compatible x y z t L := by
  have X : 1 ≤ x := by linarith
  have Y : 1 ≤ x-y := by linarith
  obtain ⟨l,p⟩ := marked_deficit (by norm_num : (0:ℝ) < 1) X hu hu1
    (by linarith : u ≤ z) (by linarith) (by linarith only [one] :
      ent x 1 - ent z u - ent (x-z) (1-u) ≤ L - ent y 1 + ent (y-t) 1)
  obtain ⟨r,q⟩ := marked_deficit (by norm_num : (0:ℝ) < 1) Y hu hu1 huz hr
    (by linarith only [two] : ent (x-y) 1 - ent (z-t) u - ent (x-y-(z-t)) (1-u) ≤
      L - ent x 1 + ent (x-y) 1)
  simp only [one_mul] at p q
  rw [show (u-z/x)^2 = (z/x-u)^2 by ring] at p
  refine ⟨l,r,?_⟩
  intro a b ha hb
  exact le_trans (le_of_eq (by ring : z/x-(z-t)/(x-y) = (z/x-u)+(u-(z-t)/(x-y))))
    (add_le_add (linearize (by linarith : 0 < x) ha p) (linearize (by linarith : 0 < x-y) hb q))

end Erdos902
#print axioms Erdos902.compatible_of_counts
