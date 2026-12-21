import Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp

namespace Erdos902
open Real Set

/-- The quadratic correction remains concave up to both endpoints. -/
theorem corrected_concave :
    ConcaveOn ℝ (Icc 0 1) (fun x : ℝ => binEntropy x + 2*x^2) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := fun x => log (1-x) - log x + 4*x)
    (f'' := fun x => -1/(1-x) - 1/x + 4) (by fun_prop) ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have h := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).add
      (((hasDerivAt_id' x).pow 2).const_mul 2)
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1 <;> first | rfl | (norm_num <;> ring) | (funext z; rfl)
  · intro x hx
    rw [interior_Icc] at hx
    have l := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).log
      (sub_pos.mpr hx.2).ne'
    have h := (l.sub ((hasDerivAt_id' x).log hx.1.ne')).add
      ((hasDerivAt_id' x).const_mul 4)
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1 <;> first | rfl | (norm_num <;> ring) | (funext z; rfl)
  · intro x hx
    rw [interior_Icc] at hx
    have a := hx.1
    have b := sub_pos.mpr hx.2
    field_simp
    nlinarith [sq_nonneg (2*x-1)]

private lemma ent_bin {m : ℝ} (hm : 0 < m) (k : ℝ) :
    ent m k = m * binEntropy (k/m) := by
  have h := ent_scale m k m hm
  rw [div_self hm.ne'] at h
  rw [← h]
  unfold ent mass binEntropy
  rw [log_one,log_inv,log_inv]
  ring

set_option maxHeartbeats 1600000 in
/-- Hypergeometric entropy deficit. The cross-multiplied form covers
a draw of the entire population as well as a marked cell of size zero. -/
theorem marked_deficit {m n k u D : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (hu : 0 ≤ u) (hun : u ≤ n) (huk : u ≤ k) (hrest : n-u ≤ m-k)
    (budget : ent m n - ent k u - ent (m-k) (n-u) ≤ D) :
    0 ≤ D ∧ 2*m*(u-n*k/m)^2 ≤ n*(m-n)*D := by
  have mp := hn.trans_le hm
  rcases hm.eq_or_lt with e | lt
  · have eq : k = u := by linarith
    subst k
    subst m
    have d : 0 ≤ D := by simpa [ent,mass] using budget
    refine ⟨d,?_⟩
    rw [mul_div_cancel_left₀ _ hn.ne']
    simp
  have p := sub_pos.mpr lt
  have left : u/n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu hn.le,(div_le_one hn).mpr hun⟩
  have right : (k-u)/(m-n) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr huk) p.le,(div_le_one p).mpr (by linarith)⟩
  have j := corrected_concave.2 left right (div_nonneg hn.le mp.le)
    (div_nonneg p.le mp.le) (by rw [← add_div,show n+(m-n) = m by ring,div_self mp.ne'])
  simp only [smul_eq_mul] at j
  have bary : n/m*(u/n)+(m-n)/m*((k-u)/(m-n)) = k/m := by field_simp; ring
  rw [bary] at j
  have mult := mul_le_mul_of_nonneg_right j mp.le
  have j' : n * (binEntropy (u/n) + 2*(u/n)^2) +
      (m-n) * (binEntropy ((k-u)/(m-n)) + 2*((k-u)/(m-n))^2) ≤
      (binEntropy (k/m)+2*(k/m)^2)*m := by
    rw [add_mul, mul_right_comm (n/m),mul_right_comm ((m-n)/m),
      div_mul_cancel₀ _ mp.ne',div_mul_cancel₀ _ mp.ne'] at mult
    exact mult
  have symmetry : ent m n - ent k u - ent (m-k) (n-u) =
      ent m k - ent n u - ent (m-n) (k-u) := by
    unfold ent
    rw [show m-k-(n-u) = m-n-(k-u) by ring]
    ring
  rw [symmetry,ent_bin mp,ent_bin hn,ent_bin p] at budget
  have sq : 2*m*(u-n*k/m)^2 ≤ n*(m-n)*D := by
    have lower : n*(2*(u/n)^2)+(m-n)*(2*((k-u)/(m-n))^2)-m*(2*(k/m)^2) ≤ D :=
      by linarith only [j',budget]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lower (mul_pos hn p).le)
    field_simp
    ring
  exact ⟨nonneg_of_mul_nonneg_right (le_trans (by positivity) sq) (mul_pos hn p),sq⟩

end Erdos902
#print axioms Erdos902.corrected_concave
#print axioms Erdos902.marked_deficit
