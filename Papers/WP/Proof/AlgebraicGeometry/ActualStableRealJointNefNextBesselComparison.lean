import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselBounds

/-! Finite comparison of the second kernel with its absolute series. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

open WP.Analysis

theorem transform (U : PowerSeries ℝ) : A * (K 0 * U) = K 2 * U := by
  rw [A, mul_assoc, ← mul_assoc (K 0)⁻¹, K_inv_mul, one_mul]

theorem K_recover (U : PowerSeries ℝ) : (K 0)⁻¹ * (K 0 * U) = U := by
  rw [← mul_assoc, K_inv_mul, one_mul]

variable {U : PowerSeries ℝ} {n : ℕ}

theorem K_lower (hw : ∀ j ≤ n, 0 ≤ cf j (K 0 * U)) :
    0.91 * cf n U ≤ 2.04 * cf n (K 2 * U) := by
  rw [← transform]
  conv => lhs; rw [← K_recover U]
  rw [cf_mul, cf_mul _ (K 0 * U), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, K_inv_theta]
  exact mul_le_mul_of_nonneg_right (by linarith [theta_bound i, A_lower i])
    (hw _ (Nat.sub_le n i))

theorem K_nonneg (hw : ∀ j ≤ n, 0 ≤ cf j (K 0 * U)) :
    0 ≤ cf n (K 2 * U) := by
  rw [← transform, cf_mul]
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (A_nonneg _) (hw _ (Nat.sub_le n _))

theorem recover_nonneg (hw : ∀ j ≤ n, 0 ≤ cf j (K 0 * U)) : 0 ≤ cf n U := by
  rw [← K_recover U, cf_mul]
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (K_inv_nonneg _ _) (hw _ (Nat.sub_le n _))

theorem K_absolute (hw : ∀ j ≤ n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ j ≤ n, cf j U ≤ cf n U) :
    cf n (mk u * U) ≤ 4.35 * cf n (K 2 * U) := by
  rw [cf_mul]
  simp_rw [coeff_mk]
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), u j * cf n U :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hu _ (Nat.sub_le n i)) (u_nonneg _)
    _ ≤ 1.94 * cf n U := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (u_sum n) (recover_nonneg hw)
    _ ≤ _ := by linarith [K_lower hw, K_nonneg hw]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
