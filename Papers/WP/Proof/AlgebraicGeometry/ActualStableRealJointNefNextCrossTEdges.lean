import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossProduct

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem crossT_edges {g : ℕ} (hg : 30 ≤ g) :
    crossT g ≤
      (6 * crossU 2 * crossU (g - 1) + 12 * crossU 3 * crossU (g - 2) +
        3 * (g : ℝ) ^ 2 * crossU 4 * crossU (g - 3)) / crossU g := by
  let f := fun h =>
    (3 * (min h (g + 1 - h) : ℕ) - 3 : ℝ) * crossU h * crossU (g + 1 - h)
  have hp := crossU_pos 4
  have hq := crossU_pos (g - 3)
  have hb : 0 ≤ 3 * (g : ℝ) * (crossU 4 * crossU (g - 3)) := by positivity
  have he (h : ℕ) (hh : 2 + 2 ≤ h) (hk : h + 3 ≤ g) :
      f h ≤ 3 * (g : ℝ) * (crossU 4 * crossU (g - 3)) := by
    have h₁ := crossU_pos h
    have h₂ := crossU_pos (g + 1 - h)
    have h₃ := cross_product (f := crossU) (b := -1) le_rfl
      (fun i _ => crossU_pos i) (fun _ hi => crossU_succ hi) (by norm_num : 1 ≤ 4)
      (h := h) (k := g + 1 - h) hh (by omega)
    rw [show h + (g + 1 - h) - 4 = g - 3 by omega] at h₃
    unfold f
    rw [mul_assoc]
    refine mul_le_mul ?_ h₃ (by positivity) (by positivity)
    have hm : min h (g + 1 - h) ≤ g := by omega
    linarith [show ((min h (g + 1 - h) : ℕ) : ℝ) ≤ g from Nat.cast_le.mpr hm]
  unfold crossT
  refine div_le_div_of_nonneg_right (le_trans (four_edges (by omega : 2 + 4 ≤ g) f hb he) ?_)
    (crossU_pos _).le
  unfold f
  rw [show min 2 (g + 1 - 2) = 2 by omega,
    show min (2 + 1) (g + 1 - (2 + 1)) = 3 by omega,
    show min (g - 2) (g + 1 - (g - 2)) = 3 by omega,
    show min (g - 1) (g + 1 - (g - 1)) = 2 by omega,
    show g + 1 - (g - 2) = 3 by omega, show g + 1 - (g - 1) = 2 by omega,
    show g + 1 - 2 = g - 1 by omega, show g + 1 - (2 + 1) = g - 2 by omega]
  norm_num
  exact le_of_eq (by ring)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
