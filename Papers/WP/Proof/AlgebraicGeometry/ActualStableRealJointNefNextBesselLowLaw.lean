import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselLowTerms

/-! Two low coefficients suffice for the entire upper law in genus two. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem low_law {n : ℕ} {U : PowerSeries ℝ} (hn : n ≤ 2) (hu : 0 ≤ cf 0 U)
    (he : ∀ j < n, -(1 / 15) * cf j U ≤ cf j (deltaSeries 2 U) ∧
      cf j (deltaSeries 2 U) ≤ 0.23 * cf j U) : UpperLaw 2 U n := by
  intro j hj
  have hs : cf j (K 2 * deltaSeries 2 U) ≤ 0.55 * cf j (K 2 * U) := by
    have h₀ := he 0 (by omega)
    have hj' : j ≤ 1 := by omega
    interval_cases j
    · rw [V_zero, V_zero]
      linarith [h₀.2]
    exact eta_one_upper hu (U_grows_two hu h₀.1) h₀.1 (he 1 hj).2
  rw [V_coeff 2, V_mul, mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ B_pos.le
  unfold crossWP
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
