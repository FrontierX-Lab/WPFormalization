import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossValues

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem cross_arithmetic {g : ℕ} (hg : 30 ≤ g) :
    (3 * (5 / 8) * (6 * g * crossU (g - 1)) +
      9 * 10 * (6 * g * crossU (g - 2)) +
      3 * (g : ℝ) ^ 2 * 420 * (6 * g * crossU (g - 3))) / crossU g ≤ (3 : ℝ) / 2 / g ∧
    (6 * 1 * crossU (g - 1) + 12 * 25 * crossU (g - 2) +
      3 * (g : ℝ) ^ 2 * 1800 * crossU (g - 3)) / crossU g ≤ (4 : ℝ) / 5 / g ^ 2 := by
  have h₁ := crossU_last hg
  obtain ⟨h₂, h₃⟩ := crossU_chain hg
  have hp : 30 ≤ (g : ℝ) := by exact_mod_cast hg
  have hq : 0 < (g : ℝ) := by linarith
  have hr : (900 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
  have hu := crossU_pos g
  have hv := crossU_pos (g - 2)
  have hw := crossU_pos (g - 3)
  have hy := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (g : ℝ) ^ 2 * crossU (g - 2))
  have hz := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (g : ℝ) ^ 4 * crossU (g - 3))
  constructor
  · rw [div_le_iff₀ hu, div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith only [h₁, h₂, h₃, hu, hy, hz]
  rw [div_le_iff₀ hu, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hq)]
  linarith only [h₁, h₂, h₃, hu, hy, hz]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
