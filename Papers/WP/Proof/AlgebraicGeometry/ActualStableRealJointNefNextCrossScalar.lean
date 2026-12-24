import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossBase

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem cross_pair_weight {x y r : ℝ} (hu : x ≤ 1) (hv : y ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hs : r ≤ 1) :
    (1 - x) * (1 - y) ≤
      (1 - (r * x + (1 - r) * y)) * (1 - (1 - r) * x) * (1 - r * y) := by
  have ht := sub_nonneg.mpr hs
  have h : 0 ≤ 1 - (r * x + (1 - r) * y) := by
    linarith [mul_le_of_le_one_right hr hu, mul_le_of_le_one_right ht hv]
  have he : 0 ≤ r * (1 - r) * (x - y) ^ 2 +
      (1 - (r * x + (1 - r) * y)) * r * (1 - r) * x * y := by positivity
  linarith only [he]

theorem cross_exp : Real.exp (2 / 5) ≤ 3 / 2 := by
  by_contra! h
  have hn := pow_lt_pow_left₀ h (by norm_num) (by decide : (5 : ℕ) ≠ 0)
  rw [← Real.exp_nat_mul, show (5 : ℕ) * ((2 / 5 : ℝ)) = 1 + 1 by norm_num,
    Real.exp_add] at hn
  have hp := Real.exp_pos 1
  nlinarith [Real.exp_one_lt_d9]

theorem cross_exp_growth {p : ℝ} {m : ℕ} (hp : 0 < p)
    (hm : (13 / 50 : ℝ) * m ≤ (2 / 5) * p) :
    (1 + 13 / 50 / p) ^ m ≤ 3 / 2 := by
  have hn := Real.add_one_le_exp (13 / 50 / p)
  rw [add_comm] at hn
  refine (pow_le_pow_left₀ (by positivity) hn m).trans ?_
  rw [← Real.exp_nat_mul]
  refine le_trans (Real.exp_le_exp.mpr ?_) cross_exp
  rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm]
  exact hm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
