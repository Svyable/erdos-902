import Cuts

/-! A finite tangent certificate. The chord for F(y) is taken only
between the two endpoints, avoiding any log derivative interval at y. -/
namespace Erdos902
open Real
noncomputable section

def weight (a r : ℝ) := (a-1)/(4*a*r)

lemma radius_bound {x a r A : ℝ} (hx : 0 < x) (xa : x ≤ a) (hr : 0 < r) (hA : 0 ≤ A) :
    ((x-1)*A/(2*x) + r^2)/(2*r) ≤ weight a r*A + r/2 := by
  have ha := hx.trans_le xa
  unfold weight
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right xa hA]

def lineG (a b c v y : ℝ) :=
  (b-c)/(a-v) - b/a + (b-c)/(a-v)^2*(y-v)

private lemma below {x y z t a b c v : ℝ} (xa : x ≤ a) (by' : b ≤ y)
    (bz : b ≤ z) (ct : c ≤ t) (xy : 1 ≤ x-y) (hb : 0 < b)
    (cb : c ≤ b) (test : c*a ≤ b*b) (va : v < a) :
    lineG a b c v y - (t-c) ≤ (z-t)/(x-y)-z/x := by
  have yp := hb.trans_le by'
  have xp : 0 < x := by linarith
  have ap := xp.trans_le xa
  have p : 0 < x-y := by linarith
  have q : 0 < a-y := by linarith
  have h := sub_pos.mpr va
  have l : lineG a b c v y ≤ (b*y/a-c)/(a-y) := by
    unfold lineG
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr cb) (sq_nonneg (y-v)),mul_nonneg (mul_nonneg ap.le (sub_nonneg.mpr cb)) (sq_nonneg (y-v))]
  have pos : 0 ≤ b*y/a-c :=
    sub_nonneg.mpr ((le_div_iff₀ ap).mpr (test.trans (mul_le_mul_of_nonneg_left by' hb.le)))
  have le : b*y/a ≤ z*y/x :=
    (div_le_div_of_nonneg_left (mul_pos hb yp).le xp xa).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bz yp.le) xp.le)
  have u := div_le_div_of_nonneg_left pos p (show x-y ≤ a-y by linarith)
  have k : (b*y/a-c)/(x-y) ≤ (z*y/x-c)/(x-y) :=
    div_le_div_of_nonneg_right (by linarith) p.le
  have e : (t-c)/(x-y) ≤ t-c := (div_le_iff₀ p).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left xy (sub_nonneg.mpr ct)])
  have id : (z-t)/(x-y)-z/x = (z*y/x-c)/(x-y) - (t-c)/(x-y) := by
    field_simp
    ring
  rw [id]
  linarith only [l,u,k,e]

def cost (a b c v r s L y : ℝ) :=
  weight a r * (L-F y+F (v-c)+slopeF (v-c)*(y-v)) +
  weight (a-b) s * (L-F a+F (a-v)-slopeF (a-v)*(y-v)) + (r+s)/2

private lemma chord {b d y P : ℝ} (hb : 1 < b) (by' : b ≤ y) (yd : y ≤ d)
    (hp : 0 ≤ P) (B C : ℝ) (l : B*b+C < P*F b) (r : B*d+C < P*F d) :
    B*y+C < P*F y := by
  have low := mul_le_mul_of_nonneg_left (support_F (hb.trans_le by') hb.le) hp
  have high := mul_le_mul_of_nonneg_left (support_F (hb.trans_le by') (hb.le.trans (by'.trans yd))) hp
  rcases le_total B (P*slopeF y) with h|h
  · linarith only [l,low,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr by')]
  · linarith only [r,high,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr yd)]

set_option maxHeartbeats 1200000 in
private lemma interpolate {a b c d v r s L y : ℝ} (hb : 1 < b)
    (by' : b ≤ y) (yd : y ≤ d) (hp : 0 ≤ weight a r)
    (l : cost a b c v r s L b < lineG a b c v b)
    (h : cost a b c v r s L d < lineG a b c v d) :
    cost a b c v r s L y < lineG a b c v y := by
  let B := weight a r*slopeF (v-c)-weight (a-b) s*slopeF (a-v)-(b-c)/(a-v)^2
  let C := cost a b c v r s L v - lineG a b c v v + weight a r*F v - B*v
  have eq (w : ℝ) : cost a b c v r s L w - lineG a b c v w =
      B*w+C-weight a r*F w := by
    unfold C B cost lineG
    ring
  have m := chord hb by' yd hp B C (by linarith only [l,eq b]) (by linarith only [h,eq d])
  linarith only [m,eq y]

set_option maxHeartbeats 1600000 in
theorem odd_cut {a b c d v r s ε : ℝ}
    (hb : 1 < b) (bd : b ≤ d) (dc : 1 < v-c) (av : 1 < a-v)
    (da : 1 < a-d) (hc : 0 ≤ c) (cb : c ≤ b) (test : c*a ≤ b*b)
    (hr : 0 < r) (hs : 0 < s) (he : 0 < ε) (slope : a ≤ weight a r)
    (cap : log 2 + ε < F a - F (a-d))
    (lo : cost a b c v r s (log 2+ε) b < lineG a b c v b)
    (hi : cost a b c v r s (log 2+ε) d < lineG a b c v d) : Excludes a b c := by
  refine ⟨ε,he,?_⟩
  intro x y z t L xa by' bz ct _ _ _ yt xy small ok
  have px : 0 < x := by linarith
  have pa := px.trans_le xa
  have P := pa.le.trans slope
  have Q : 0 ≤ weight (a-b) s := by
    have p : 0 < a-b := by linarith
    exact div_nonneg (by linarith : 0 ≤ a-b-1) (by positivity)
  have A : 0 ≤ L - F y + F (y-t) := ok.1
  have B : 0 ≤ L - F x + F (x-y) := ok.2.1
  have bound : y ≤ d := by
    by_contra! h
    linarith only [cap,B,small,loss_endpoint xy h.le (by linarith : 0 ≤ d) xa]
  have upper := interpolate hb by' bound P lo hi
  have lower := below xa by' bz ct xy (by linarith) cb test (by linarith : v < a)
  have l := radius_bound px xa hr A
  have m := radius_bound (by linarith : 0 < x-y) (by linarith : x-y ≤ a-b) hs B
  have pressure := ok.2.2 r s hr hs
  have q := loss_endpoint xy (le_refl y) (by linarith) xa
  have w := support_F av (show 1 ≤ a-y by linarith)
  have vbound : weight (a-b) s * (L-F x+F (x-y)) ≤
      weight (a-b) s * (log 2+ε-F a+F (a-v)-slopeF (a-v)*(y-v)) :=
    mul_le_mul_of_nonneg_left (by linarith only [q,w,small]) Q
  have p := support_F dc yt
  have debt : 1 ≤ weight a r * slopeF (v-c) := by
    have u := slope_bound dc (show v-c ≤ a by linarith)
    have pp : 0 < 1/a := by positivity
    exact (le_of_eq (by field_simp : 1 = a * (1/a))).trans
      (mul_le_mul slope u pp.le P)
  have payment := mul_le_mul_of_nonneg_right debt (sub_nonneg.mpr ct)
  have ub := mul_le_mul_of_nonneg_left
    (show L-F y+F (y-t) ≤ log 2+ε-F y+(F (v-c)+slopeF (v-c)*(y-t-(v-c))) by
      linarith only [small,p]) P
  unfold cost at upper
  unfold F at *
  linarith only [upper,lower,l,m,pressure,vbound,payment,ub]

end
end Erdos902
#print axioms Erdos902.odd_cut
