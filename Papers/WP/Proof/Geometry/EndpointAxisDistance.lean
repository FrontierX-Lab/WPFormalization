import Papers.WP.Proof.Geometry.EndpointNoncrossingBound
import Papers.WP.Proof.Geometry.AxisTubeCoordinates

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial

theorem endpointFrame_axis_transverse (x y t : ℝ) (hxy : x < y) :
    (conjugateAxis (endpointFrame x y hxy) t).re /
      (conjugateAxis (endpointFrame x y hxy) t).im =
        y / (y - x) ^ 2 * Real.exp t + x / Real.exp t := by
  rw [conjugateAxis, smul_axis_re_div_im]
  simp only [endpointFrame, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
  field_simp [sub_ne_zero.mpr hxy.ne', Real.exp_ne_zero]

/-- The endpoint cross ratio is a lower bound for the hyperbolic cosine
of every genuine distance between the two actual geodesics. -/
theorem endpoint_ratio_le_cosh_distance (x y s t : ℝ)
    (hx : 0 < x) (hxy : x < y) :
    (x + y) / (y - x) ≤
      Real.cosh (dist (axis s) (conjugateAxis (endpointFrame x y hxy) t)) := by
  let z := conjugateAxis (endpointFrame x y hxy) t
  have htrans := CyclicCoordinates.transverse_distance_le_dist_axis z s
  have hcosh : Real.cosh (Real.arsinh |z.re / z.im|) ≤ Real.cosh (dist z (axis s)) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (abs_nonneg _)),
        abs_of_nonneg dist_nonneg]
      exact htrans)
  have hcalc : (x + y) / (y - x) ≤ Real.cosh (Real.arsinh |z.re / z.im|) := by
    rw [Real.cosh_arsinh, sq_abs]
    have hformula := endpointFrame_axis_transverse x y t hxy
    change z.re / z.im = _ at hformula
    rw [hformula]
    have hr := Real.sq_sqrt (show 0 ≤ 1 +
        (y / (y - x) ^ 2 * Real.exp t + x / Real.exp t) ^ 2 by positivity)
    have hident : 1 + (y / (y - x) ^ 2 * Real.exp t + x / Real.exp t) ^ 2 -
        ((x + y) / (y - x)) ^ 2 =
        (y / (y - x) ^ 2 * Real.exp t - x / Real.exp t) ^ 2 := by
      field_simp [sub_ne_zero.mpr hxy.ne', Real.exp_ne_zero]
      ring
    have hC := endpoint_ratio_pos x y hx hxy
    have hs := Real.sqrt_nonneg (1 + (y / (y - x) ^ 2 * Real.exp t + x / Real.exp t) ^ 2)
    nlinarith only [hr, hident, hC, hs,
      sq_nonneg (y / (y - x) ^ 2 * Real.exp t - x / Real.exp t)]
  simpa only [dist_comm] using hcalc.trans hcosh

/-- Sharp pointwise separation of two actual axes in the normalized
configuration. The only geometric hypotheses are the two nonintersection
statements used in the classical proof, plus the actual product trace bound. -/
theorem standard_width_sum_le_axis_distance (x y a b : ℝ)
    (hx : 0 < x) (hxy : x < y) (ha : 0 < a) (hb : 0 < b)
    (h₁ : Disjoint (range (conjugateAxis (endpointFrame x y hxy)))
      (range (conjugateAxis (diagonal a * endpointFrame x y hxy))))
    (h₂ : Disjoint (range axis)
      (range (conjugateAxis (endpointTranslation x y hxy b))))
    (ht : 2 ≤ |Matrix.trace (diagonal a * (endpointTranslation x y hxy b)⁻¹).val|)
    (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (a / 2)) + Real.arsinh (1 / Real.sinh (b / 2)) ≤
      dist (axis s) (conjugateAxis (endpointFrame x y hxy) t) := by
  have hcosh := (cosh_width_sum_le_endpoint_ratio x y a b hx hxy ha hb h₁ h₂ ht).trans
    (endpoint_ratio_le_cosh_distance x y s t hx hxy)
  have hwidth : 0 ≤ Real.arsinh (1 / Real.sinh (a / 2)) +
      Real.arsinh (1 / Real.sinh (b / 2)) := by
    apply add_nonneg <;> apply Real.arsinh_nonneg_iff.mpr <;>
      apply one_div_nonneg.mpr <;> apply Real.sinh_nonneg_iff.mpr <;> linarith
  rwa [Real.cosh_le_cosh, abs_of_nonneg hwidth, abs_of_nonneg dist_nonneg] at hcosh

end WP.Geometry.HyperbolicCollar
