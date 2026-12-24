import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassLower

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem mass_polynomial (t m : ℝ) (hm : 0 ≤ m) (ht : 2 * m + 7 ≤ t) :
    (m + 1) * (2 * t + 7) + (2 * t + 3 - 2 * m) ^ 2 / 4 ≤
      Real.pi ^ 2 / 15 * t * (2 * t + 7) := by
  have hp : (13 : ℝ) / 20 ≤ Real.pi ^ 2 / 15 := by nlinarith [Real.pi_gt_d4]
  have ht' : 0 ≤ t := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp ht') (by positivity))
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ (3 / 10 : ℝ) * (t + (2 * m + 7)) - 9 / 20 by linarith)]

theorem early_floor (P : PsiTheory) {g m : ℕ} (hg : m + 4 ≤ g) :
    let b := 2 * ((3 * g - 2 : ℕ) : ℝ) + 1
    (ratioWeight b m + weightRise b m ^ 2 / 4) * rawChild P g m ≤
      ratioWeight b m * rawChild P g (m + 1) := by
  let t := 3 * g - 2 - (3 + m)
  have he : t + 3 + m = 3 * g - 2 := by unfold t; omega
  have ht : 2 * (m : ℝ) + 7 ≤ t := by
    exact_mod_cast (show 2 * m + 7 ≤ t by unfold t; omega)
  have hp := mass_polynomial t m (Nat.cast_nonneg _) ht
  have h₁ := mul_le_mul_of_nonneg_right hp
    (rawChild_pos P (g := g) (m := m) (by omega) (by omega)).le
  have h₂ := mul_le_mul_of_nonneg_left (raw_mass_lower P (by omega) he)
    (show 0 ≤ 2 * (t : ℝ) + 7 by positivity)
  simp only [← he, ratioWeight, weightRise, Nat.cast_add, Nat.cast_ofNat]
  convert h₁.trans (le_trans (le_of_eq (by ring)) h₂) using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
