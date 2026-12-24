import Papers.WP.Proof.Geometry.CanonicalTwoIdealTriangleArea

noncomputable section
open scoped UpperHalfPlane
open Set MeasureTheory
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

theorem oneIdeal_orient_I_identity (p z : ℍ) :
    kleinDenom p * kleinDenom z * orient Complex.I (klein p) (klein z) =
      4 * (z.re - p.re) := by
  have hp := (kleinDenom_pos p).ne'
  have hz := (kleinDenom_pos z).ne'
  simp only [orient, cross, klein, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  dsimp only [kleinDenom] at *
  field_simp
  ring

/-- The literal three-point Klein determinant, evaluated against a real-centered circle. -/
theorem oneIdeal_circle_orient_identity (p q z : ℍ) (c R : ℝ) :
    kleinDenom p * kleinDenom q * kleinDenom z * orient (klein p) (klein q) (klein z) =
      4 * (q.re - p.re) * ((z.re - c) ^ 2 + z.im ^ 2 - R ^ 2) +
        4 * (z.re - q.re) * ((p.re - c) ^ 2 + p.im ^ 2 - R ^ 2) +
        4 * (p.re - z.re) * ((q.re - c) ^ 2 + q.im ^ 2 - R ^ 2) := by
  have hp := (kleinDenom_pos p).ne'
  have hq := (kleinDenom_pos q).ne'
  have hz := (kleinDenom_pos z).ne'
  simp only [orient, cross, klein, Complex.sub_re, Complex.sub_im]
  dsimp only [kleinDenom] at *
  field_simp
  ring

theorem oneIdeal_mem_triangle_iff (a b c z : ℂ) (h : 0 < orient a b c) :
    z ∈ convexHull ℝ {a, b, c} ↔
      0 ≤ orient a b z ∧ 0 ≤ orient b c z ∧ 0 ≤ orient c a z := by
  constructor
  · intro hz
    have h₁ := convexHull_orient_nonneg a b {a, b, c} (by
      intro x hx
      rcases hx with rfl | rfl | rfl
      exacts [by simp, by simp, h.le]) z hz
    have h₂ := convexHull_orient_nonneg b c {a, b, c} (by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · rw [← orient_cyclic]; exact h.le
      · simp
      · simp) z hz
    have h₃ := convexHull_orient_nonneg c a {a, b, c} (by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · simp
      · rw [orient_cyclic]; exact h.le
      · simp) z hz
    exact ⟨h₁, h₂, h₃⟩
  · exact fun hz => triangle_of_orient a b c z h hz.1 hz.2.1 hz.2.2

/-- Exact hull identification for the actual closed region with ideal vertex infinity.
The circle and endpoint conditions are genuine coordinate geometry, not area inputs. -/
theorem oneIdeal_klein_hull_iff (p q z : ℍ) (c R : ℝ) (hx : p.re < q.re)
    (hp : (p.re - c) ^ 2 + p.im ^ 2 = R ^ 2)
    (hq : (q.re - c) ^ 2 + q.im ^ 2 = R ^ 2) :
    klein z ∈ convexHull ℝ {Complex.I, klein p, klein q} ↔
      p.re ≤ z.re ∧ z.re ≤ q.re ∧ R ^ 2 ≤ (z.re - c) ^ 2 + z.im ^ 2 := by
  have hi := oneIdeal_orient_I_identity p q
  have hpos : 0 < orient Complex.I (klein p) (klein q) := by
    have hc : 0 < kleinDenom p * kleinDenom q := mul_pos (kleinDenom_pos p) (kleinDenom_pos q)
    nlinarith
  rw [oneIdeal_mem_triangle_iff _ _ _ _ hpos]
  have hleft : 0 ≤ orient Complex.I (klein p) (klein z) ↔ p.re ≤ z.re := by
    have he := oneIdeal_orient_I_identity p z
    have hc : 0 < kleinDenom p * kleinDenom z := mul_pos (kleinDenom_pos p) (kleinDenom_pos z)
    constructor <;> intro h <;> nlinarith
  have hright : 0 ≤ orient (klein q) Complex.I (klein z) ↔ z.re ≤ q.re := by
    rw [orient_reverse]
    have he := oneIdeal_orient_I_identity q z
    have hc : 0 < kleinDenom q * kleinDenom z := mul_pos (kleinDenom_pos q) (kleinDenom_pos z)
    constructor <;> intro h <;> nlinarith
  have hcircle : 0 ≤ orient (klein p) (klein q) (klein z) ↔
      R ^ 2 ≤ (z.re - c) ^ 2 + z.im ^ 2 := by
    have he := oneIdeal_circle_orient_identity p q z c R
    simp only [hp, hq, sub_self, mul_zero, add_zero] at he
    have hc : 0 < kleinDenom p * kleinDenom q * kleinDenom z :=
      mul_pos (mul_pos (kleinDenom_pos p) (kleinDenom_pos q)) (kleinDenom_pos z)
    have hx' : 0 < 4 * (q.re - p.re) := by linarith
    constructor <;> intro h <;> nlinarith
  rw [hleft, hcircle, hright]
  tauto

/-- The actual finite point on the genuine circle; the strict parameter bounds supply ℍ. -/
def oneIdealCirclePoint (c R t : ℝ) (hR : 0 < R) (ht : t ∈ Ioo 0 Real.pi) : ℍ :=
  ⟨circleCurve c R t, mul_pos hR (Real.sin_pos_of_mem_Ioo ht)⟩

theorem oneIdealCirclePoint_circle (c R t : ℝ) (hR : 0 < R) (ht : t ∈ Ioo 0 Real.pi) :
    ((oneIdealCirclePoint c R t hR ht).re - c) ^ 2 +
      (oneIdealCirclePoint c R t hR ht).im ^ 2 = R ^ 2 := by
  change (c + R * Real.cos t - c) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2
  rw [add_sub_cancel_left]
  exact circle_identity R t

theorem closedSemiIdealTriangle_eq_klein_hull (c R a b : ℝ) (hR : 0 < R)
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a < b) :
    closedSemiIdealTriangle c R a b = klein ⁻¹' convexHull ℝ
      {Complex.I, klein (oneIdealCirclePoint c R b hR hb),
        klein (oneIdealCirclePoint c R a hR ha)} := by
  have hx : (oneIdealCirclePoint c R b hR hb).re <
      (oneIdealCirclePoint c R a hR ha).re := by
    have hc := Real.strictAntiOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab
    change c + R * Real.cos b < c + R * Real.cos a
    simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hc hR) c
  ext z
  rw [mem_preimage, oneIdeal_klein_hull_iff _ _ _ c R hx
    (oneIdealCirclePoint_circle c R b hR hb) (oneIdealCirclePoint_circle c R a hR ha)]
  rfl

end WP.Geometry.HyperbolicGaussBonnet
