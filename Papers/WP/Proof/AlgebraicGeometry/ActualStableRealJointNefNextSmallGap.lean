import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSmallHandle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSmallTop

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem genus_three_bound {x y : ℝ} (hx : 9 / 2 ≤ x)
    (hy : y - 47209 / 9216 * x ^ 3 ≤
      87911 / 368640 * x ^ 4 + 13 / 20 * (47209 / 9216 * x ^ 3 - 41591 / 3072 * x ^ 2)) :
    36 * (y * (41591 / 3072 * x ^ 2)) < 33 * (47209 / 9216 * x ^ 3) ^ 2 := by
  let a : ℝ := 47209 / 9216
  let b : ℝ := 41591 / 3072
  let c : ℝ := 87911 / 368640
  have hx' : 0 < x := by linarith
  have hp : 0 < (33 * a ^ 2 - 36 * c * b) * x ^ 2 -
      36 * 33 / 20 * a * b * x + 36 * 13 / 20 * b ^ 2 := by
    unfold a b c
    linarith only [hx, sq_nonneg (x - 9 / 2)]
  have hp' := mul_pos (pow_pos hx' 4) hp
  unfold a b c at hp'
  linarith only [hp', mul_le_mul_of_nonneg_right hy (sq_nonneg x)]

theorem genus_three_last (P : PsiTheory) :
    mixedJ P 3 3 * mixedJ P 3 5 < mixedJ P 3 4 ^ 2 := by
  have h := difference_step P (g := 3) [] 3 (by decide) (by decide)
  obtain ⟨h₄, h₅⟩ := genus_three_top P
  norm_num [genus_three_shell, h₄, h₅] at h
  have hk := genus_three_bound (x := Real.pi ^ 2 / 2)
    (by nlinarith [Real.pi_gt_three]) (y := normalized P 3 [3] 0) (sub_le_iff_le_add.mpr h)
  apply OnePoint.windowWeight P (by decide) (by decide : 1 ≤ 4) (by decide)
  rw [bracketB_eq_normalized_zero P 3 (4 - 1) (by decide) (by decide),
    bracketB_eq_normalized_zero P 3 (4 + 1) (by decide) (by decide),
    bracketB_eq_normalized_zero P 3 4 (by decide) (by decide)]
  norm_num [h₄, h₅]
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
