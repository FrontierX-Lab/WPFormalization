import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselMoment

/-! Numerical control of inverse coefficients by the deflated weight ratio. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

open WP.Analysis

theorem theta_pair : theta 0 4 ≤ 1.993 ∧ 1.97 ≤ theta 0 3 := by
  have h₀ := rational_convolution 0
  have h₁ := rational_convolution 1
  have h₂ := rational_convolution 2
  have h₃ := rational_convolution 3
  have h₄ := rational_convolution 4
  norm_num [Finset.sum_range_succ, rationalKernel, Nat.factorial,
    show oddFactorial 0 = 1 by decide, show oddFactorial 1 = 3 by decide,
    show oddFactorial 2 = 15 by decide, show oddFactorial 3 = 105 by decide,
    show oddFactorial 4 = 945 by decide] at h₀ h₁ h₂ h₃ h₄
  have ht : rationalTheta 3 = 31 / 1890 := by linarith
  have hu : rationalTheta 4 = 127 / 37800 := by linarith
  rw [theta_rational, theta_rational, ht, hu]
  push_cast
  constructor
  · have h := pow_le_pow_left₀ (sq_nonneg Real.pi) pi_sq 4
    linarith
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.1415) Real.pi_gt_d4.le 6
  linarith

theorem theta_bound (n : ℕ) : theta 0 n ≤ 2.04 := by
  have hc : (0 : ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl,y₀_pos.le⟩
  have hw := weight_nonneg 0 hc
  have hbase : theta 0 4 + 13 / 7 * weight 0 4 ≤ 2.04 := by
    norm_num [weight]
    linarith [theta_pair.1, theta_pair.2]
  by_cases hn : n ≤ 4
  · exact (theta_monotone_of_weight_nonneg 0 hw hn).trans (by linarith [theta_pair.1])
  suffices h : theta 0 n + 13 / 7 * weight 0 n ≤ 2.04 by
    linarith [hw n]
  have h4 : 4 ≤ n := by omega
  clear hn
  induction n, h4 using Nat.le_induction with
  | base => exact hbase
  | succ j hj ih =>
    have h := (weight_ratio 0 ⟨le_rfl, y₀_pos⟩ j).trans
      (mul_le_mul_of_nonneg_right kernel_one.2 (hw _))
    have he : weight 0 (j + 1) = theta 0 (j + 1) - theta 0 j := by simp [weight]
    linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
