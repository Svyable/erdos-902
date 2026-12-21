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
lemma interpolate {a b c d v r s L y lft : ℝ} (hb : 1 < lft)
    (by' : lft ≤ y) (yd : y ≤ d) (hp : 0 ≤ weight a r)
    (l : cost a b c v r s L lft < lineG a b c v lft)
    (h : cost a b c v r s L d < lineG a b c v d) :
    cost a b c v r s L y < lineG a b c v y := by
  let B := weight a r*slopeF (v-c)-weight (a-b) s*slopeF (a-v)-(b-c)/(a-v)^2
  let C := cost a b c v r s L v - lineG a b c v v + weight a r*F v - B*v
  have eq (w : ℝ) : cost a b c v r s L w - lineG a b c v w =
      B*w+C-weight a r*F w := by
    unfold C B cost lineG
    ring
  have m := chord hb by' yd hp B C (by linarith only [l,eq lft]) (by linarith only [h,eq d])
  linarith only [m,eq y]

/-- The radii may depend on the first pool size y. -/
def RadiusAt (a b c v ε y : ℝ) : Prop :=
  ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ a ≤ weight a r ∧
    cost a b c v r s (log 2+ε) y < lineG a b c v y

set_option maxHeartbeats 1600000 in
theorem piecewise_cut {a b c d v ε : ℝ}
    (hb : 1 < b) (bd : b ≤ d) (dc : 1 < v-c) (av : 1 < a-v)
    (da : 1 < a-d) (hc : 0 ≤ c) (cb : c ≤ b) (test : c*a ≤ b*b)
    (cap : log 2 + ε < F a - F (a-d))
    (pieces : ∀ y, b ≤ y → y ≤ d → RadiusAt a b c v ε y) : FixedCut a b c ε := by
  intro x y z t L xa by' bz ct _ _ _ yt xy small ok
  have px : 0 < x := by linarith
  have pa := px.trans_le xa
  have B : 0 ≤ L - F x + F (x-y) := ok.2.1
  have bound : y ≤ d := by
    by_contra! h
    linarith only [cap,B,small,loss_endpoint xy h.le (by linarith : 0 ≤ d) xa]
  obtain ⟨r,s,hr,hs,slope,upper⟩ := pieces y by' bound
  have P := pa.le.trans slope
  have Q : 0 ≤ weight (a-b) s := by
    have p : 0 < a-b := by linarith
    exact div_nonneg (by linarith : 0 ≤ a-b-1) (by positivity)
  have A : 0 ≤ L - F y + F (y-t) := ok.1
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

set_option maxHeartbeats 1600000 in
theorem odd_cut {a b c d v r s ε : ℝ}
    (hb : 1 < b) (bd : b ≤ d) (dc : 1 < v-c) (av : 1 < a-v)
    (da : 1 < a-d) (hc : 0 ≤ c) (cb : c ≤ b) (test : c*a ≤ b*b)
    (hr : 0 < r) (hs : 0 < s) (he : 0 < ε) (slope : a ≤ weight a r)
    (cap : log 2 + ε < F a - F (a-d))
    (lo : cost a b c v r s (log 2+ε) b < lineG a b c v b)
    (hi : cost a b c v r s (log 2+ε) d < lineG a b c v d) : Excludes a b c := by
  refine ⟨ε,he,piecewise_cut hb bd dc av da hc cb test cap ?_⟩
  intro y by' yd
  exact ⟨r,s,hr,hs,slope,interpolate hb by' yd (by linarith : 0 ≤ weight a r) lo hi⟩

end
end Erdos902
#print axioms Erdos902.odd_cut


/-! Explicit checks at the three odd levels. Thresholds and radii are
from Patel (15 Dec 2026). The chord endpoints and positive slack are
verified with real inequalities using rational partial sums. -/
namespace Erdos902
open Real
noncomputable section

def major (m k h ε : ℝ) (n : ℕ) :=
  ε + hiLog (2*k) m n + (k-1+h)*hiLog k (k-1) n - (m-1)*loLog m (m-1) n

lemma major_le {m k h ε : ℝ} (n : ℕ) (hm : 1 < m) (hk : 1 < k)
    (hkm : m ≤ 2*k) (hp : 0 ≤ k-1+h) :
    log 2+ε-F m+F k+slopeF k*h ≤ major m k h ε n := by
  have l := mul_le_mul_of_nonneg_left
    (log_box (by linarith : m-1 ≤ m) (sub_pos.mpr hm) n).1 (sub_pos.mpr hm).le
  have u := mul_le_mul_of_nonneg_left
    (log_box (by linarith : k-1 ≤ k) (sub_pos.mpr hk) n).2 hp
  have w := (log_box hkm (by linarith) n).2
  rw [log_div (by linarith : 2*k ≠ 0) (by linarith : m ≠ 0),
    log_mul (by norm_num) (by linarith : k ≠ 0)] at w
  rw [expand_F hm,expand_F hk]
  unfold major slopeF
  linarith only [l,u,w]

lemma cap_check {a d ε : ℝ} (n : ℕ) (ha : 1 < a) (hd : 1 < a-d)
    (h : a ≤ 2*(a-d)) (gap : major a (a-d) 0 ε n < 0) :
    log 2 + ε < F a - F (a-d) := by
  linarith only [gap, major_le (ε := ε) (h := 0) n ha hd h (by linarith)]

lemma end_check {a b c v r s ε w : ℝ} (n : ℕ)
    (ha : 1 < a) (hw : 1 < w) (hk : 1 < v-c) (hm : 1 < a-v)
    (hwk : w ≤ 2*(v-c)) (ham : a ≤ 2*(a-v))
    (hc : 1 ≤ w-c) (haw : 1 ≤ a-w)
    (p : 0 ≤ weight a r) (q : 0 ≤ weight (a-b) s)
    (gap : weight a r * major w (v-c) (w-v) ε n +
      weight (a-b) s * major a (a-v) (v-w) ε n + (r+s)/2 < lineG a b c v w) :
    cost a b c v r s (log 2+ε) w < lineG a b c v w := by
  have l := major_le (ε := ε) (h := w-v) n hw hk hwk (by linarith)
  have u := major_le (ε := ε) (h := v-w) n ha hm ham (by linarith)
  unfold cost
  rw [show log 2+ε-F a+F (a-v)-slopeF (a-v)*(w-v) =
      log 2+ε-F a+F (a-v)+slopeF (a-v)*(v-w) by ring]
  exact lt_of_le_of_lt (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left l p) (mul_le_mul_of_nonneg_left u q)) le_rfl) gap

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem overlap3 : Excludes 5.66419 2.562183 1 := by
  apply odd_cut (d := 2.571183) (v := 2.566807) (r := 0.031620) (s := 0.020365) (ε := 0.0000000001)
  all_goals try solve | norm_num [weight]
  · apply cap_check 9 <;> norm_num [major,hiLog,loLog,series]
  · apply end_check 9 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 9 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem overlap5 : Excludes 24.18689 11.839412 5.66419 := by
  apply odd_cut (d := 11.844412) (v := 11.840132) (r := 0.0055233) (s := 0.0051130) (ε := 0.0000000001)
  all_goals try solve | norm_num [weight]
  · apply cap_check 4 <;> norm_num [major,hiLog,loLog,series]
  · apply end_check 4 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 4 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem overlap7 : Excludes 98.25464 48.87636 24.18689 := by
  apply odd_cut (d := 48.87736) (v := 48.876523) (r := 0.0012766) (s := 0.0012557) (ε := 0.0000000001)
  all_goals try solve | norm_num [weight]
  · apply cap_check 3 <;> norm_num [major,hiLog,loLog,series]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]
  · apply end_check 3 <;> norm_num [weight,lineG,major,hiLog,loLog,series]

open Filter

theorem eighth_profile : ∀ᶠ n in atTop, EighthProfile n :=
  profile_of_cuts (assemble ⟨overlap3,overlap5,overlap7⟩)

/-- The ninth-step improvement for ordinary tournaments. -/
theorem schutte_lower :
    ∀ᶠ n : ℕ in atTop, (7715233/10000000 : ℝ)*n*2^n ≤ (f n : ℝ) :=
  eventual_transfer eighth_profile

end
end Erdos902
#print axioms Erdos902.overlap3
#print axioms Erdos902.overlap5
#print axioms Erdos902.overlap7
#print axioms Erdos902.eighth_profile
#print axioms Erdos902.schutte_lower

#print axioms Erdos902.piecewise_cut
