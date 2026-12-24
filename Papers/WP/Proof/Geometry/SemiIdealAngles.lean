import Papers.WP.Proof.Geometry.SemiIdealArea
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open scoped UpperHalfPlane RealInnerProductSpace
open Set MeasureTheory InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The genuine positively oriented Euclidean circle, whose upper half is
orthogonal to the real boundary of the Poincare half-plane. -/
def circleCurve (c R t : ℝ) : ℂ := ⟨c + R * Real.cos t, R * Real.sin t⟩

/-- The unit tangent pointing toward increasing circle parameter. -/
def circleTangent (t : ℝ) : ℂ := ⟨-Real.sin t, Real.cos t⟩

theorem hasDerivAt_circleCurve (c R t : ℝ) :
    HasDerivAt (circleCurve c R) (R • circleTangent t) t := by
  have h := ((((Real.hasDerivAt_cos t).const_mul R).const_add c).ofReal_comp).add
    ((((Real.hasDerivAt_sin t).const_mul R).ofReal_comp).mul_const Complex.I)
  convert h using 1
  · funext x
    apply Complex.ext <;> simp only [circleCurve, Pi.add_apply, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
  · apply Complex.ext <;> simp only [circleTangent, Complex.smul_re, Complex.smul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring

theorem norm_circleTangent (t : ℝ) : ‖circleTangent t‖ = 1 := by
  rw [Complex.norm_def]
  have h : Complex.normSq (circleTangent t) = 1 := by
    simpa [circleTangent, Complex.normSq_apply, sq] using Real.sin_sq_add_cos_sq t
  rw [h, Real.sqrt_one]

/-- The angle at the right finite vertex, between the upward vertical side
and the circle side entering the triangle. -/
theorem angle_vertical_circleTangent (t : ℝ) (h0 : 0 ≤ t) (hpi : t ≤ Real.pi) :
    angle Complex.I (circleTangent t) = t := by
  rw [angle, Complex.norm_I, norm_circleTangent, one_mul, div_one]
  simpa [Complex.inner, circleTangent] using Real.arccos_cos h0 hpi

/-- The left finite vertex uses the opposite circle tangent. -/
theorem angle_vertical_neg_circleTangent (t : ℝ) (h0 : 0 ≤ t) (hpi : t ≤ Real.pi) :
    angle Complex.I (-circleTangent t) = Real.pi - t := by
  rw [angle_neg_right, angle_vertical_circleTangent t h0 hpi]

/-- Poincare tangent vectors at `z` are measured by the Euclidean vectors
scaled by `1 / z.im`. This scaling preserves their actual inner-product angle. -/
theorem poincare_tangent_angle (z : ℍ) (v w : ℂ) :
    angle ((1 / z.im) • v) ((1 / z.im) • w) = angle v w := by
  exact angle_smul_smul (one_div_ne_zero z.im_pos.ne') v w

/-- Angle defect for the actual open semicircle/vertical triangle.  Both
angles are angles of actual inward-pointing boundary tangent vectors.
At `a = 0` or `b = pi` the respective limiting ideal angle is zero. -/
theorem volume_semiIdealTriangle_angle_defect (c R a b : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    volume (semiIdealTriangle c R a b) = ENNReal.ofReal
      (Real.pi - angle Complex.I (-circleTangent b) - angle Complex.I (circleTangent a)) := by
  rw [angle_vertical_neg_circleTangent b (ha.trans hab) hb,
    angle_vertical_circleTangent a ha (hab.trans hb)]
  convert volume_semiIdealTriangle c R a b hR ha hab hb using 1
  congr 1
  ring

/-- At finite vertices this is literally the angle computed using the
Poincare metric scaling, rather than a named angle-defect assumption. -/
theorem volume_semiIdealTriangle_poincare_angle_defect
    (c R a b : ℝ) (hR : 0 < R) (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    let za : ℍ := ⟨circleCurve c R a, mul_pos hR (Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb))⟩
    let zb : ℍ := ⟨circleCurve c R b, mul_pos hR (Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb)⟩
    volume (semiIdealTriangle c R a b) = ENNReal.ofReal
      (Real.pi - angle ((1 / zb.im) • Complex.I) ((1 / zb.im) • (-circleTangent b))
        - angle ((1 / za.im) • Complex.I) ((1 / za.im) • circleTangent a)) := by
  dsimp only
  rw [poincare_tangent_angle, poincare_tangent_angle]
  exact volume_semiIdealTriangle_angle_defect c R a b hR ha.le hab hb.le

/-- The two finite-vertex angles can equivalently be computed from the
actual derivative of the original circle curve, with its two inward signs. -/
theorem volume_semiIdealTriangle_derivative_angle_defect
    (c R a b : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    volume (semiIdealTriangle c R a b) = ENNReal.ofReal
      (Real.pi - angle Complex.I (-deriv (circleCurve c R) b)
        - angle Complex.I (deriv (circleCurve c R) a)) := by
  rw [(hasDerivAt_circleCurve c R b).deriv, (hasDerivAt_circleCurve c R a).deriv,
    ← smul_neg, angle_smul_right_of_pos _ _ hR, angle_smul_right_of_pos _ _ hR]
  exact volume_semiIdealTriangle_angle_defect c R a b hR ha hab hb

end WP.Geometry.HyperbolicGaussBonnet
