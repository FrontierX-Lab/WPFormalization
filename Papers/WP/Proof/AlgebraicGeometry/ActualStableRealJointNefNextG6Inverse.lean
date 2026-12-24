import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidFive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropFiniteJets

/-! Genus 6. Restore the next coefficients of the inverse kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem kernel_to_5 :
    realCoeff (barK 0) 8 = 1 / 1389404016000 * ρ ^ 8 ∧
    realCoeff (barK 0) 9 = -1 / 237588086736000 * ρ ^ 9 ∧
    realCoeff (barK 0) 10 = 1 / 49893498214560000 * ρ ^ 10 ∧
    realCoeff (barK 0) 11 = -1 / 12623055048283680000 * ρ ^ 11 := by
  norm_num [← Bessel.K_base, Bessel.K_coeff, oddFactorial, Finset.prod_range_succ, Nat.factorial]
  repeat' constructor
  all_goals ring

theorem five_theta :
    rationalTheta 11 = 3324754717 / 70258191363360000 ∧
    rationalTheta 12 = 1982765468311237 / 206765641690886678400000 ∧
    rationalTheta 13 = 22076500342261 / 11360749543455312000000 := by
  have h11 := rational_convolution 11
  have h12 := rational_convolution 12
  have h13 := rational_convolution 13
  norm_num [rationalKernel, Finset.sum_range_succ, oddFactorial, Finset.prod_range_succ,
    Nat.factorial, four_theta] at h11 h12 h13
  repeat' constructor
  all_goals linarith

theorem inverse_5 :
    PowerSeries.coeff 11 ((Bessel.K 0)⁻¹) = 3324754717 / 70258191363360000 * ρ ^ 11 ∧
    PowerSeries.coeff 12 ((Bessel.K 0)⁻¹) = 1982765468311237 / 206765641690886678400000 * ρ ^ 12 ∧
    PowerSeries.coeff 13 ((Bessel.K 0)⁻¹) = 22076500342261 / 11360749543455312000000 * ρ ^ 13 :=
      by
  norm_num [Bessel.K_inv_theta, theta_rational, five_theta]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
