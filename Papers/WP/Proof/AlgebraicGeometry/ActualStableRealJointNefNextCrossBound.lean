import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossMEdges
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossTEdges
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossNumeric

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem crossM_bound {g : ℕ} (hg : 30 ≤ g) : crossM g ≤ (3 : ℝ) / 2 / g := by
  obtain ⟨h₁, h₂, h₃⟩ := crossR_values
  have h₄ := crossR_le (Nat.sub_le g 1)
  have h₅ := crossR_le (Nat.sub_le g 2)
  have h₆ := crossR_le (Nat.sub_le g 3)
  have h₇ := crossR_pos (by omega : 1 ≤ g - 2)
  have h₈ := crossR_pos (by omega : 1 ≤ g - 3)
  refine le_trans (crossM_edges hg) (le_trans ?_ (cross_arithmetic hg).1)
  rw [h₁]
  refine div_le_div_of_nonneg_right ?_ (crossU_pos g).le
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₄ (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h₅ h₇.le (by norm_num)))
    (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity)) h₆ h₈.le (by positivity))

theorem crossT_bound {g : ℕ} (hg : 30 ≤ g) : crossT g ≤ (4 : ℝ) / 5 / g ^ 2 := by
  obtain ⟨_, h₂, h₃, h₄⟩ := crossU_values
  have hu := crossU_pos g
  have h₅ := crossU_pos (g - 1)
  have h₆ := crossU_pos (g - 2)
  have h₇ := crossU_pos (g - 3)
  refine le_trans (crossT_edges hg) (le_trans ?_ (cross_arithmetic hg).2)
  gcongr

theorem cross_squeeze {g : ℕ} (hg : 30 ≤ g) {G : ℝ}
    (h₁ : -(61 / 40) * crossM g - (32 / 9) * (17 / 4) * crossT g ≤ G)
    (h₂ : G ≤ (61 / 20) * crossM g) : -(1 / 10) ≤ G ∧ G ≤ 6 / 25 := by
  have hp : (30 : ℝ) ≤ g := by exact_mod_cast hg
  have hq : 0 < (g : ℝ) := by linarith
  have hM : crossM g ≤ 1 / 20 := by
    refine (crossM_bound hg).trans ?_
    rw [div_le_iff₀ hq]
    linarith
  have hT : crossT g ≤ 1 / 1125 := by
    refine (crossT_bound hg).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos hq)]
    nlinarith
  constructor <;> linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
