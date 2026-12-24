import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossProduct

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem crossM_edges {g : ℕ} (hg : 30 ≤ g) :
    crossM g ≤
      (3 * crossR 1 * crossR (g - 1) + 9 * crossR 2 * crossR (g - 2) +
        3 * (g : ℝ) ^ 2 * crossR 3 * crossR (g - 3)) / crossU g := by
  let f := fun h =>
    (if h ≤ g - h then 3 * h - 1 else 3 * (g - h : ℕ) - 2 : ℝ) * crossR h * crossR (g - h)
  have hp := crossR_pos (by norm_num : 1 ≤ 3)
  have hq := crossR_pos (by omega : 1 ≤ g - 3)
  have hb : 0 ≤ 3 * (g : ℝ) * (crossR 3 * crossR (g - 3)) := by positivity
  have he (h : ℕ) (hh : 1 + 2 ≤ h) (hk : h + 3 ≤ g) :
      f h ≤ 3 * (g : ℝ) * (crossR 3 * crossR (g - 3)) := by
    have h₁ := crossR_pos (by omega : 1 ≤ h)
    have h₂ := crossR_pos (by omega : 1 ≤ g - h)
    have h₃ := cross_product (f := crossR) (b := 5) (by norm_num)
      (fun _ hi => crossR_pos hi) (fun _ hi => crossR_succ hi) (by norm_num : 1 ≤ 3)
      (h := h) (k := g - h) hh (by omega)
    rw [show h + (g - h) = g by omega] at h₃
    unfold f
    rw [mul_assoc]
    refine mul_le_mul ?_ h₃ (by positivity) (by positivity)
    split
    · linarith [show (h : ℝ) ≤ g by exact_mod_cast (show h ≤ g by omega)]
    · linarith [show ((g - h : ℕ) : ℝ) ≤ g by exact_mod_cast Nat.sub_le g h]
  unfold crossM
  refine div_le_div_of_nonneg_right (le_trans (four_edges (by omega : 1 + 4 ≤ g) f hb he) ?_)
    (crossU_pos _).le
  unfold f
  rw [ite_eq_left (by omega : 1 ≤ g - 1), ite_eq_left (by omega : 1 + 1 ≤ g - (1 + 1)),
    ite_eq_right (by omega : ¬g - 2 ≤ g - (g - 2)),
    ite_eq_right (by omega : ¬g - 1 ≤ g - (g - 1)),
    show g - (g - 2) = 2 by omega, show g - (g - 1) = 1 by omega]
  norm_num
  exact le_of_eq (by ring)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
