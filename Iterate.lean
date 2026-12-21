import Variance

namespace Erdos902
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : Digraph V}

/-- Use the large branch again with a fresh variance budget. -/
theorem three_levels (ht : G.IsTournament) {s : ℕ} (hs : 10 ≤ s)
    (hn : s+4 ≤ Fintype.card V) (H : Level G (s+4) (s+6)) :
    (243228*s/10000 + 16)*2^s ≤ Fintype.card V + 1 := by
  let a := 25325*s/10000 + 6
  let b := 55778*s/10000 + 7
  let i := 5325*s/10000 - 3
  let j := 5128*s/10000 - 3
  let k := 5058*s/10000 - 3
  have ai : 10000*i+30000 ≤ 5325*s := by dsimp [i]; omega
  have aj : 10000*j+30000 ≤ 5128*s := by dsimp [j]; omega
  have ak : 10000*k+30000 ≤ 5058*s := by dsimp [k]; omega
  have al : 25325*s+50001 ≤ 10000*a := by dsimp [a]; omega
  have au : 10000*a ≤ 25325*s+60000 := by dsimp [a]; omega
  have bl : 55778*s+60001 ≤ 10000*b := by dsimp [b]; omega
  have bu : 10000*b ≤ 55778*s+70000 := by dsimp [b]; omega
  have bi : 46*(s+6)*(2*i+5)+3 ≤ 3*(s+4)^2+46*(s+6)*(s+4) := by
    nlinarith [Nat.mul_le_mul_left (s+6) ai]
  have bj : 46*a*(2*j+5)+3 ≤ 3*(s+3)^2+46*a*(s+3) := by
    nlinarith [Nat.mul_le_mul_left a aj, Nat.mul_le_mul_left s au]
  have bk : 46*b*(2*k+5)+3 ≤ 3*(s+2)^2+46*b*(s+2) := by
    nlinarith [Nat.mul_le_mul_left b ak, Nat.mul_le_mul_left s bu]
  by_cases L : Level G (s+3) (2*(s+6)+i+1)
  · have A : Level G (s+3) a := fun U hu =>
      le_trans (by dsimp [a,i]; omega : a ≤ 2*(s+6)+i+1) (L U hu)
    by_cases M : Level G (s+2) (2*a+j+1)
    · have B : Level G (s+2) b := fun U hu =>
        le_trans (by dsimp [a,b,j]; omega : b ≤ 2*a+j+1) (M U hu)
      have z := variance_bound ht (by omega) B (by omega) (by omega : 9*k ≤ 5*(s+2)) bk
      exact (Nat.mul_le_mul_right _ (by dsimp [b,k]; omega :
        243228*s/10000+16 ≤ 4*b+2*k+s)).trans z
    · have z := variance_small ht (by omega) A (by omega) (by omega : 9*j ≤ 5*a) bj M
      rw [show 2^(s+3) = 8*2^s by ring, ← Nat.mul_assoc] at z
      have l := Nat.mul_le_mul_right (2^s) (by omega :
        243228*s/10000+16 ≤ (a+(s+3))*8)
      exact l.trans ((Nat.le_add_right _ _).trans (z.trans (Nat.le_succ _)))
  · have z := variance_small ht hn H (by omega) (by omega : 9*i ≤ 5*(s+6)) bi L
    rw [show 2^(s+4) = 16*2^s by ring, ← Nat.mul_assoc] at z
    have l := Nat.mul_le_mul_right (2^s) (by omega :
      243228*s/10000+16 ≤ (s+6+(s+4))*16)
    exact l.trans ((Nat.le_add_right _ _).trans (z.trans (Nat.le_succ _)))

/-- A finite implication. The level-eight premise is explicit. -/
theorem after_eight (ht : G.IsTournament) {s : ℕ} (hs : 10 ≤ s)
    (hn : s+2 ≤ Fintype.card V)
    (H : Level G (s+2) (19700989*s/100000)) :
    (79003988*s/100000 - 12)*2^s ≤ Fintype.card V + 1 := by
  let h := 19700989*s/100000
  let k := 50016*s/100000 - 3
  have hu : 100000*h ≤ 19700989*s := by dsimp [h]; omega
  have ku : 100000*k+300000 ≤ 50016*s := by dsimp [k]; omega
  have budget : 46*h*(2*k+5)+3 ≤ 3*(s+2)^2+46*h*(s+2) := by
    nlinarith [Nat.mul_le_mul_left h ku, Nat.mul_le_mul_left s hu]
  have z := variance_bound ht (by omega) H (by omega) (by omega : 9*k ≤ 5*(s+2)) budget
  exact (Nat.mul_le_mul_right _ (by dsimp [k]; omega :
    79003988*s/100000-12 ≤ 4*(19700989*s/100000)+2*k+s)).trans z

theorem iterated_f (s : ℕ) (hs : 10 ≤ s) :
    (243228*s/10000+16)*2^s - 1 ≤ f (s+5) := by
  obtain ⟨m,hm,hG⟩ := tournament_exists (s+5)
  refine le_csInf ⟨m,hm,hG⟩ ?_
  rintro l ⟨hl,G,ht,hS⟩
  have one {W : Type} [Fintype W] {T : Digraph W}
      (hh : HasPropertyS T (s+5)) : Level T (s+5) 1 := by
    intro F hF
    obtain ⟨x,_,hx⟩ := hh F hF
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hn : s+5 ≤ Fintype.card (Fin l) := by simpa using hl
  have next : Level G (s+4) (s+6) := by
    intro A ha
    exact fresh_witnesses ht hn (by decide : 0 < 1) (one hS) A (by omega)
  have z := three_levels ht (by omega) (by omega) next
  rw [Fintype.card_fin] at z
  exact Nat.sub_le_of_le_add z

open Filter

/-- The precise input from page 2 of Patel's note. Only minimizing tournaments
with order at most n 2^n matter. We round down strictly below 197.00990. -/
def EighthProfile (n : ℕ) : Prop :=
  f n ≤ n*2^n → ∀ G : Digraph (Fin (f n)), G.IsTournament → HasPropertyS G n →
    Level G (n-8) (19700989*n/100000)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
/-- Finite transfer. No assumption is made about the order beyond the
guard in EighthProfile. The rational conclusion exceeds 1975099/2560000. -/
theorem transfer_f (n : ℕ) (hn : 400000010 ≤ n) (profile : EighthProfile n) :
    7715233*n*2^n ≤ 10000000*f n := by
  by_cases cap : f n ≤ n*2^n
  · have mem : n ≤ f n ∧ ∃ G : Digraph (Fin (f n)), G.IsTournament ∧ HasPropertyS G n := by
      unfold f
      exact Nat.sInf_mem (tournament_exists n)
    obtain ⟨size,G,ht,hS⟩ := mem
    have H := profile cap G ht hS
    obtain ⟨s,rfl⟩ : ∃ s, n = s+10 := ⟨n-10, by omega⟩
    have L : Level G (s+2) (19700989*s/100000) := by
      intro A ha
      exact le_trans (by omega : 19700989*s/100000 ≤ 19700989*(s+10)/100000)
        (H A (by omega))
    have z := after_eight ht (by omega) (by rw [Fintype.card_fin]; omega) L
    rw [Fintype.card_fin] at z
    have scale : 7715233*(s+10)*1024 + 10000000 ≤
        10000000*(79003988*s/100000-12) := by
      have low : 79003988*s ≤ 100000*(79003988*s/100000-12)+1300000 := by omega
      linarith only [low, hn]
    have r := Nat.mul_le_mul_right (2^s) scale
    rw [Nat.add_mul, Nat.mul_assoc 10000000] at r
    have pos : 0 < 2^s := by positivity
    rw [show 2^(s+10) = 1024*2^s by ring, ← Nat.mul_assoc]
    omega
  · rw [Nat.mul_assoc]
    omega

theorem eventual_transfer (profile : ∀ᶠ n in atTop, EighthProfile n) :
    ∀ᶠ n : ℕ in atTop, (7715233/10000000 : ℝ) * n * 2^n ≤ (f n : ℝ) := by
  filter_upwards [profile, eventually_ge_atTop 400000010] with n p hn
  have z : (7715233 : ℝ)*n*2^n ≤ 10000000*(f n : ℝ) := by
    exact_mod_cast transfer_f n hn p
  linarith

theorem strict_gain : (1975099 : ℝ)/2560000 < 7715233/10000000 := by norm_num

end Erdos902
#print axioms Erdos902.three_levels
#print axioms Erdos902.after_eight
#print axioms Erdos902.iterated_f
#print axioms Erdos902.transfer_f
#print axioms Erdos902.eventual_transfer
#print axioms Erdos902.strict_gain
