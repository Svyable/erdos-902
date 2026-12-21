import Seeds
import Dual

/-! A limitation theorem for the normalized two-count method.
The witnesses below need only satisfy Shared. No tournament is built. -/
namespace Erdos902
open Real

/-- The closure of the two initial levels under arbitrary shared-count
exclusions with nonnegative slack, including arbitrary weakening. -/
inductive Derived : ℕ → ℝ → Prop where
  | zero : Derived 0 0
  | one : Derived 1 1
  | weaken {i : ℕ} {a b : ℝ} : Derived i a → b ≤ a → Derived i b
  | step {i : ℕ} {a b c ε : ℝ} : Derived (i+1) b → Derived i c →
      0 ≤ ε → SharedCut a b c ε → Derived (i+2) a

theorem Derived.relaxed {i : ℕ} {a b c ε : ℝ} (p : Derived (i+1) b) (q : Derived i c)
    (slack : 0 ≤ ε) (cut : FixedCut a b c ε) : Derived (i+2) a := by
  refine Derived.step p q slack ?_
  intro x y z t L xa by' bz ct yr zr tz yt xy small ok
  exact cut x y z t L xa by' bz ct yr zr tz yt xy small ok.1

/-- Check that the actual ten-level coefficient uses only these rules. -/
theorem derived_ten : Derived 10 789.549468999 := by
  have p0 := Derived.zero
  have p1 := Derived.one
  have p2 := Derived.relaxed (i := 0) p1 p0 (by norm_num : (0:ℝ) ≤ 0.0000000001) fixed2
  have p3 := Derived.step (i := 1) p2 p1 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct3
  have p4 := Derived.relaxed (i := 2) p3 p2 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct4
  have p5 := Derived.relaxed (i := 3) p4 p3 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct5
  have p6 := Derived.relaxed (i := 4) p5 p4 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct6
  have p7 := Derived.relaxed (i := 5) p6 p5 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct7
  have p8 := Derived.relaxed (i := 6) p7 p6 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct8
  have p9 := Derived.relaxed (i := 7) p8 p7 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct9
  have p10 := Derived.relaxed (i := 8) p9 p8 (by norm_num : (0:ℝ) ≤ 0.0000000001) direct10
  exact p10

noncomputable def envelope : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2.565
  | 3 => 5.69
  | 4 => 11.9
  | i+5 => 0.8*2^(i+5)-1.15

private lemma large_envelope (i : ℕ) : 24 ≤ envelope (i+5) := by
  rw [envelope,pow_add]
  have h : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  linarith

private lemma double_envelope (i : ℕ) :
    envelope (i+5+1) = 2*envelope (i+5)+1.15 := by
  change 0.8*2^(i+5+1)-1.15 = 2*(0.8*2^(i+5)-1.15)+1.15
  rw [pow_succ]
  ring

private def Fits (x b c : ℝ) : Prop :=
  ∃ t : ℝ, c ≤ t ∧ b ≤ x ∧ t ≤ b ∧ 1 ≤ b-t ∧ 1 ≤ x-b ∧ Shared x b b t (log 2)

private lemma fits (i : ℕ) : Fits (envelope (i+2)) (envelope (i+1)) (envelope i) := by
  match i with
  | 0 =>
    refine ⟨0,?_,?_,?_,?_,?_,seed2⟩ <;> norm_num [envelope]
  | 1 =>
    refine ⟨1,?_,?_,?_,?_,?_,seed3⟩ <;> norm_num [envelope]
  | 2 =>
    refine ⟨2.565,?_,?_,?_,?_,?_,seed4⟩ <;> norm_num [envelope]
  | 3 =>
    refine ⟨5.69,?_,?_,?_,?_,?_,?_⟩
    all_goals try solve | norm_num [envelope]
    have e : envelope 5 = 24.45 := by norm_num [envelope]
    rw [show envelope (3+2) = 24.45 from e]
    exact seed5
  | 4 =>
    have h := independent_tail (show (24:ℝ) ≤ 24.45 by norm_num)
    refine ⟨24.45*(24.45/(2*24.45+1.15)),?_,?_,?_,?_,?_,?_⟩
    all_goals try solve | norm_num [envelope]
    have a : envelope (4+2) = 2*24.45+1.15 := by norm_num [envelope]
    have b : envelope (4+1) = 24.45 := by norm_num [envelope]
    rw [a,b]
    exact h.2.2
  | j+5 =>
    have m := large_envelope j
    have b := large_envelope (j+1)
    change 24 ≤ envelope (j+5+1) at b
    have eq := double_envelope j
    have eq' := double_envelope (j+1)
    change envelope (j+5+2) = 2*envelope (j+5+1)+1.15 at eq'
    rw [eq']
    let y := envelope (j+5+1)
    obtain ⟨low,room,ok⟩ := independent_tail b
    refine ⟨y*(y/(2*y+1.15)),?_,?_,?_,room,?_,ok⟩
    all_goals try unfold y
    all_goals linarith

theorem derived_le_envelope {i : ℕ} {a : ℝ} (proof : Derived i a) : a ≤ envelope i := by
  induction proof with
  | zero => exact le_rfl
  | one => exact le_rfl
  | weaken _ h ih => exact h.trans ih
  | @step i a b c ε _ _ he cut p q =>
    obtain ⟨t,ct,bx,tb,bt,xb,ok⟩ := fits i
    by_contra! h
    exact cut _ _ _ _ _ h.le p p (q.trans ct) bx bx tb bt xb (by linarith) ok

/-- Uniform over depths, coefficients, and choices of exclusion proof. -/
theorem growth_barrier {i : ℕ} {a : ℝ} (proof : Derived i a) :
    a + 1/2 < (4/5:ℝ)*2^i := by
  have h := derived_le_envelope proof
  suffices envelope i + 1/2 < (4/5:ℝ)*2^i by linarith
  match i with
  | 0 | 1 | 2 | 3 | 4 => norm_num [envelope]
  | j+5 => rw [envelope]; linarith

/-- Even a depth chosen separately at each n cannot escape this constant
through the finite budget used by level_transfer. -/
theorem transfer_barrier {n i k d : ℕ} {a : ℝ} (hn : 0 < n) (hd : 0 < d)
    (proof : Derived i a)
    (budget : (k:ℝ)*n*2^(i+1) + d*((i:ℝ)+4) ≤ d*(2*(a*n)+n)) :
    5*k < 4*d := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have strict := mul_lt_mul_of_pos_left (growth_barrier proof) (show (0:ℝ) < d*n by positivity)
  have p : (0:ℝ) < n*2^i := by positivity
  rw [pow_succ] at budget
  have r : (5:ℝ)*k < 4*d := by
    apply lt_of_mul_lt_mul_right _ p.le
    linarith only [budget,strict,show (0:ℝ) ≤ d*((i:ℝ)+4) by positivity]
  exact_mod_cast r

/-- Even externally supplied levels at arbitrary indices cannot generate
a superlinear normalized gain if their own normalized coefficients stay bounded.
M may depend on the initial information but must be uniform over levels. -/
theorem bounded_restart (a : ℕ → ℝ) {M : ℝ} (big : 26 ≤ M)
    (start : a 0 + 1.15 ≤ M) (next : a 1 + 1.15 ≤ M*2)
    (source : ∀ i : ℕ, a (i+2) + 1.15 ≤ M*2^(i+2) ∨
      ∃ ε : ℝ, 0 ≤ ε ∧ SharedCut (a (i+2)) (a (i+1)) (a i) ε) :
    ∀ j : ℕ, a j + 1.15 ≤ M*2^j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simpa using start
    | 1 => simpa using next
    | i+2 =>
      rcases source i with given | ⟨ε,he,cut⟩
      · exact given
      have p := ih (i+1) (by omega)
      have q := ih i (by omega)
      let b := M*2^(i+1)-1.15
      have hb : a (i+1) ≤ b := by unfold b; linarith
      have h : 24 ≤ b := by
        have ge : (1:ℝ) ≤ 2^(i+1) := one_le_pow₀ (by norm_num)
        unfold b
        linarith only [big,mul_le_mul_of_nonneg_left ge (by linarith : 0 ≤ M)]
      have lower : a i ≤ (b-1.15)/2 := by
        unfold b
        rw [pow_succ]
        linarith only [q]
      obtain ⟨ct,room,ok⟩ := independent_tail h
      by_contra! fail
      have xa : 2*b+1.15 ≤ a (i+2) := by
        rw [pow_succ] at fail
        unfold b
        linarith only [fail]
      exact cut _ _ _ _ _ xa hb hb (lower.trans ct) (by linarith) (by linarith)
        (by linarith only [room]) room (by linarith) (by linarith) ok

end Erdos902
#print axioms Erdos902.bounded_restart
#print axioms Erdos902.Derived.relaxed
#print axioms Erdos902.derived_ten
#print axioms Erdos902.derived_le_envelope
#print axioms Erdos902.growth_barrier
#print axioms Erdos902.transfer_barrier
