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
    (z-t)/(x-y) - z/x ≤ ((x-1)*A/(2*x) + a^2)/(2*a) +
      ((x-y-1)*B/(2*(x-y)) + b^2)/(2*b)

theorem compatible_of_counts {x y z t u L : ℝ}
    (_hy : 0 ≤ y) (ht : 0 ≤ t) (hnt : 1 ≤ y-t)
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
  rw [show (u-(z-t)/(x-y))^2 = ((z-t)/(x-y)-u)^2 by ring] at q
  refine ⟨l,r,?_⟩
  intro a b ha hb
  exact le_trans (le_of_eq (by ring : (z-t)/(x-y)-z/x = (u-z/x)+((z-t)/(x-y)-u)))
    (add_le_add (linearize (by linarith : 0 < x) ha p) (linearize (by linarith : 0 < x-y) hb q))

private lemma norm_ent {n : ℝ} (hn : 0 < n) (x y : ℝ) :
    ent x y / n = ent (x/n) (y/n) := by
  rw [← ent_scale x y n hn, mul_div_cancel_left₀ _ hn.ne']

/-- Preserve the shared marked fraction before the quadratic relaxation. -/
def Shared (x y z t L : ℝ) : Prop :=
  Compatible x y z t L ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u ≤ z-t ∧ 1-u ≤ x-y-(z-t) ∧
    ent x 1 + ent y 1 ≤ L + ent z u + ent (x-z) (1-u) + ent (y-t) 1 ∧
    ent x 1 ≤ L + ent (z-t) u + ent (x-y-(z-t)) (1-u)

private lemma normalize {r n y z t u L : ℝ} (hn : 0 < n)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hnt : n ≤ y-t)
    (hu : 0 ≤ u) (hun : u ≤ n) (huz : u ≤ z-t) (hr : n-u ≤ r-y-(z-t))
    (one : ent r n + ent y n ≤ L + ent z u + ent (r-z) (n-u) + ent (y-t) n)
    (two : ent r n ≤ L + ent (z-t) u + ent (r-y-(z-t)) (n-u)) :
    Shared (r/n) (y/n) (z/n) (t/n) (L/n) := by
  have p := div_le_div_of_nonneg_right one hn.le
  have q := div_le_div_of_nonneg_right two hn.le
  have s := div_le_div_of_nonneg_right hr hn.le
  have f := div_le_div_of_nonneg_right huz hn.le
  have g := div_le_div_of_nonneg_right hnt hn.le
  simp only [add_div, norm_ent hn, sub_div, div_self hn.ne'] at p q s f g
  refine ⟨?_,u/n,div_nonneg hu hn.le,(div_le_one hn).mpr hun,f,s,p,q⟩
  exact compatible_of_counts (div_nonneg hy hn.le) (div_nonneg ht hn.le) g
    (div_nonneg hu hn.le) ((div_le_one hn).mpr hun) f s p q

set_option maxHeartbeats 1200000 in
/-- Normalized finite version of the two-predecessor obstruction. The
same y,z,t work for every pair of positive tangent radii. -/
theorem tournament_shared {V : Type*} [Fintype V] {G : Digraph V}
    (ht : G.IsTournament) {n b c : ℕ} (hn : 0 < n) (prop : HasPropertyS G n) (S : Finset V)
    (hr : n ≤ (witnesses G S).card) (hb : n ≤ b)
    (B : Level G (S.card+1) b) (C : Level G (S.card+2) c) :
    let r := (witnesses G S).card
    let x := (r : ℝ)/n
    let L := (log (Fintype.card V : ℝ) + 11*room r)/n
    ∃ y z t : ℝ, (b : ℝ)/n ≤ y ∧ (b : ℝ)/n ≤ z ∧ (c : ℝ)/n ≤ t ∧
      y ≤ x ∧ z ≤ x ∧ t ≤ z ∧ 1 ≤ y-t ∧ 1 ≤ x-y ∧ Shared x y z t L := by
  intro r x L
  obtain ⟨y,z,t,u,by',bz,ct,yr,zr,tz,un,uz,rest,nt,inside,p,q⟩ :=
    tournament_entropy ht hn prop S hr hb B C
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have mono {i j : ℕ} (le : i ≤ j) : (i : ℝ)/n ≤ (j : ℝ)/n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr le) hp.le
  have ty : t ≤ y := by omega
  have xy : n ≤ r-y := by dsimp [r]; omega
  have yt : (n : ℝ) ≤ (y : ℝ)-t := by
    rw [← Nat.cast_sub ty]
    exact_mod_cast nt
  have xt : (n : ℝ) ≤ (r : ℝ)-y := by
    rw [← Nat.cast_sub (show y ≤ r from yr)]
    exact_mod_cast xy
  refine ⟨(y : ℝ)/n,(z : ℝ)/n,(t : ℝ)/n,mono by',mono bz,mono ct,
    mono yr,mono zr,mono tz,?_,?_,?_⟩
  · rw [← sub_div]
    exact (one_le_div hp).mpr yt
  · unfold x
    rw [← sub_div]
    exact (one_le_div hp).mpr xt
  rw [Nat.cast_sub zr,Nat.cast_sub un,Nat.cast_sub ty] at p
  rw [Nat.cast_sub inside,Nat.cast_sub yr,Nat.cast_sub tz,Nat.cast_sub un] at q
  apply normalize hp (Nat.cast_nonneg y) (Nat.cast_nonneg t) yt (Nat.cast_nonneg u)
    (Nat.cast_le.mpr un) _ _ p q
  · rw [← Nat.cast_sub tz]
    exact_mod_cast uz
  · rw [← Nat.cast_sub un, ← Nat.cast_sub tz, ← Nat.cast_sub yr, ← Nat.cast_sub inside]
    exact_mod_cast rest

theorem tournament_pressure {V : Type*} [Fintype V] {G : Digraph V}
    (ht : G.IsTournament) {n b c : ℕ} (hn : 0 < n) (prop : HasPropertyS G n) (S : Finset V)
    (hr : n ≤ (witnesses G S).card) (hb : n ≤ b)
    (B : Level G (S.card+1) b) (C : Level G (S.card+2) c) :
    let r := (witnesses G S).card
    let x := (r : ℝ)/n
    let L := (log (Fintype.card V : ℝ) + 11*room r)/n
    ∃ y z t : ℝ, (b : ℝ)/n ≤ y ∧ (b : ℝ)/n ≤ z ∧ (c : ℝ)/n ≤ t ∧
      y ≤ x ∧ z ≤ x ∧ t ≤ z ∧ 1 ≤ y-t ∧ 1 ≤ x-y ∧ Compatible x y z t L := by
  intro r x L
  obtain ⟨y,z,t,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := tournament_shared ht hn prop S hr hb B C
  exact ⟨y,z,t,h1,h2,h3,h4,h5,h6,h7,h8,h9.1⟩

end Erdos902
#print axioms Erdos902.tournament_shared
#print axioms Erdos902.compatible_of_counts
#print axioms Erdos902.tournament_pressure
