import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidG6

/-! Genus 7. Restore the next coefficients of the inverse kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem kernel_to_6 :
    realCoeff (barK 0) 12 = 1 / 3786916514485104000000 * ρ ^ 12 ∧
    realCoeff (barK 0) 13 = -1 / 1329207696584271504000000 * ρ ^ 13 ∧
    realCoeff (barK 0) 14 = 1 / 539658324813214230624000000 * ρ ^ 14 := by
  norm_num [← Bessel.K_base, Bessel.K_coeff, oddFactorial, Finset.prod_range_succ, Nat.factorial]
  repeat' constructor
  all_goals ring

theorem genus6_theta :
    rationalTheta 14 = 65053034220152267 / 165201528004045172640000000 ∧
    rationalTheta 15 = 925118910976041358111 / 11593479791962281316495392000000 ∧
    rationalTheta 16 = 16555640865486520478399 / 1023839773835630038339852800000000 := by
  have h14 := rational_convolution 14
  have h15 := rational_convolution 15
  have h16 := rational_convolution 16
  norm_num [rationalKernel, Finset.sum_range_succ, oddFactorial, Finset.prod_range_succ,
    Nat.factorial, four_theta, five_theta] at h14 h15 h16
  repeat' constructor
  all_goals linarith

theorem inverse_6 :
    PowerSeries.coeff 14 ((Bessel.K 0)⁻¹) = 65053034220152267 / 165201528004045172640000000 * ρ
      ^ 14 ∧
    PowerSeries.coeff 15 ((Bessel.K 0)⁻¹) = 925118910976041358111 /
      11593479791962281316495392000000 * ρ ^ 15 ∧
    PowerSeries.coeff 16 ((Bessel.K 0)⁻¹) = 16555640865486520478399 /
      1023839773835630038339852800000000 * ρ ^ 16 := by
  norm_num [Bessel.K_inv_theta, theta_rational, genus6_theta]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
