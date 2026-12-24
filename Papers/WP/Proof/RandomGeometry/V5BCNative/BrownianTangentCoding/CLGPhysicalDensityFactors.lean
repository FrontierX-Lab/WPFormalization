import Papers.WP.Proof.Probability.OriginalPositiveBridgeMinimum
import Papers.WP.Proof.Probability.OriginalRadialWindowBalance
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeDensity

/-! Exact comparison of the conditional minimum densities in the finite
excursion and the two-sided original radial process. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

open WP.Probability.Wiener

private theorem gaussianHeat_coefficient (s : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal x s y =
      (Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ * Real.exp (-(y - x)^2 / (2 * s)) := rfl

/-- Multiplication by the physical two-sided minimum density cancels exactly
its denominator in the printed Radon–Nikodym factor. The result is the
actual window heat weight times the finite positive-bridge minimum density. -/
theorem clgPrintedLifetimeDensity_mul_planeMinimum_eq
    (T s : ℝ≥0) (hT : 0 < T) (hs : 0 < s) (x y z : ℝ)
    (hz : 0 < z) (hzm : z < min x y) :
    clgPrintedLifetimeDensity T s x y z * (1 / x + 1 / y - 2 * z / (x * y)) =
      (radialEndpointCoefficient s x y / (radialPinningHeat T 0).toReal) *
        (positiveBridgeMinimumRawDensity s x y z /
          (1 - positiveBridgeMinimumAntiderivative s x y 0)) := by
  have hx : 0 < x := hz.trans (hzm.trans_le (min_le_left x y))
  have hy : 0 < y := hz.trans (hzm.trans_le (min_le_right x y))
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hCoef : 1 / x + 1 / y - 2 * z / (x * y) = (x + y - 2 * z) / (x * y) := by
    field_simp [hx.ne', hy.ne']
    ring
  have hMin : 0 < 1 / x + 1 / y - 2 * z / (x * y) := by
    rw [hCoef]
    exact div_pos (by linarith [(lt_min_iff.mp hzm).1, (lt_min_iff.mp hzm).2]) (mul_pos hx hy)
  have hSurv : 0 < 1 - Real.exp (-2 * x * y / (s : ℝ)) := by
    apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hx) hy) hs'
  have hExp : -((x + y - 2 * z)^2 - (y - x)^2) / (2 * (s : ℝ)) =
      -2 * (x - z) * (y - z) / (s : ℝ) := by
    field_simp [hs'.ne']
    ring
  rw [clgPrintedLifetimeDensity, if_pos ⟨hz, hzm⟩,
    radialEndpointCoefficient_div_pinningHeat_eq_windowFactor T s hT x y hx hy]
  unfold positiveBridgeMinimumRawDensity positiveBridgeMinimumAntiderivative
  simp only [sub_zero, gaussianHeat_coefficient, sub_neg_eq_add]
  change (Real.sqrt (2 * Real.pi * (T : ℝ)^3) / (2 * x * y) *
      ((Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ * Real.exp (-(y - x)^2 / (2 * s)) -
        (Real.sqrt (2 * Real.pi * (s : ℝ)))⁻¹ * Real.exp (-(x + y)^2 / (2 * s))) *
    (2 * (x + y - 2 * z) / (s : ℝ) *
      Real.exp (-((x + y - 2 * z)^2 - (y - x)^2) / (2 * (s : ℝ))) /
        ((1 - Real.exp (-2 * x * y / (s : ℝ))) * (1 / x + 1 / y - 2 * z / (x * y))))) *
      (1 / x + 1 / y - 2 * z / (x * y)) = _
  rw [hExp, add_comm y x]
  have hW : y + x - 2 * z ≠ 0 :=
    (show 0 < y + x - 2 * z by linarith [(lt_min_iff.mp hzm).1, (lt_min_iff.mp hzm).2]).ne'
  have hU : 1 - Real.exp (-(2 * x * y / (s : ℝ))) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))).ne'
  field_simp [hMin.ne', hSurv.ne', hW, hU]

end WP.V5.Brownian.TangentCoding
