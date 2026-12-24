import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidG7

/-! Genus 8. Restore the next coefficients of the inverse kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem kernel_to_7 :
    realCoeff (barK 0) 15 = -1 / 250941121038144617240160000000 * ρ ^ 15 ∧
    realCoeff (barK 0) 16 = 1 / 132496911908140357902804480000000 * ρ ^ 16 ∧
    realCoeff (barK 0) 17 = -1 / 78835662585343512952168665600000000 * ρ ^ 17 := by
  norm_num [← Bessel.K_base, Bessel.K_coeff, oddFactorial, Finset.prod_range_succ, Nat.factorial]
  repeat' constructor
  all_goals ring

theorem genus7_theta :
    rationalTheta 17 = 8089941578146657681 / 2468886557294540830487040000000 ∧
    rationalTheta 18 = 29167285342563717499865628061 / 43925985080467379019485588128896000000000 ∧
    rationalTheta 19 = 21194489326041221593005331 / 157513653845516338878432993868800000000 := by
  have h17 := rational_convolution 17
  have h18 := rational_convolution 18
  have h19 := rational_convolution 19
  norm_num [rationalKernel, Finset.sum_range_succ, oddFactorial, Finset.prod_range_succ,
    Nat.factorial, four_theta, five_theta, genus6_theta] at h17 h18 h19
  repeat' constructor
  all_goals linarith

theorem inverse_7 :
    PowerSeries.coeff 17 ((Bessel.K 0)⁻¹) = 8089941578146657681 /
      2468886557294540830487040000000 * ρ ^ 17 ∧
    PowerSeries.coeff 18 ((Bessel.K 0)⁻¹) = 29167285342563717499865628061 /
      43925985080467379019485588128896000000000 * ρ ^ 18 ∧
    PowerSeries.coeff 19 ((Bessel.K 0)⁻¹) = 21194489326041221593005331 /
      157513653845516338878432993868800000000 * ρ ^ 19 := by
  norm_num [Bessel.K_inv_theta, theta_rational, genus7_theta]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
