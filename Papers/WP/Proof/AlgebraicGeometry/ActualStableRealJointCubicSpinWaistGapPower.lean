import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistErrorLine

/-! Convert logarithmic separation into uniform bounds for every power of the waist length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Metric
open scoped Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

theorem waist_gap_power (n : ℕ) {κ r D L : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hn : 0 ≤ D)
    (he : D / 2 * Real.exp (8 * κ / L) < 2 * r) :
    D ≤ 4 * r * n.factorial / (8 * κ) ^ n * L ^ n := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hh := mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (8 * κ / L) (by positivity) n) (by positivity : 0 ≤ D / 2)
  have hu := hh.trans he.le
  rw [← mul_div_assoc,div_pow] at hu
  have hv := (div_le_iff₀ hf).mp hu
  rw [← mul_div_assoc] at hv
  have hw := (div_le_iff₀ (pow_pos hL n)).mp hv
  rw [← mul_div_right_comm]
  apply (le_div_iff₀ (by positivity : 0 < (8 * κ) ^ n)).mpr
  linarith only [hw]

theorem waist_combined_power (n : ℕ) {κ r D L C B d : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hn : 0 ≤ D)
    (he : D / 2 * Real.exp (8 * κ / L) < 2 * r)
    {e : ℂ} (hB : 0 ≤ B) (hb : ‖e‖ ≤ B * D) :
    16 * C * π ^ 2 * (L / d) ^ n + ‖e‖ ≤
      (16 * C * π ^ 2 / d ^ n + B * (4 * r * n.factorial / (8 * κ) ^ n)) * L ^ n := by
  rw [add_mul,div_pow,← mul_div_assoc,mul_div_right_comm,mul_assoc B]
  exact add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left
    (waist_gap_power n hκ hL hn he) hB))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
