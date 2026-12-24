import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidG8

/-! Genus 9. Restore the next coefficients of the inverse kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem kernel_to_8 :
    realCoeff (barK 0) 18 = 1 / 52504551281838779626144331289600000000 * ρ ^ 18 ∧
    realCoeff (barK 0) 19 = -1 / 38905872499842535702972949485593600000000 * ρ ^ 19 ∧
    realCoeff (barK 0) 20 = 1 / 31902815449870879276437818578186752000000000 * ρ ^ 20 := by
  norm_num [← Bessel.K_base, Bessel.K_coeff, oddFactorial, Finset.prod_range_succ, Nat.factorial]
  repeat' constructor
  all_goals ring

theorem genus8_theta :
    rationalTheta 20 = 20504534628406556573233443388891 /
      751994935604099297230320009342973440000000000 ∧
    rationalTheta 21 = 3342730069684120811652882591487741 /
      604973089375901483719090353698155378176000000000 ∧
    rationalTheta 22 = 22256729848336009246732182756923251 /
      19877687222351048750770111621510819568640000000000 := by
  have h20 := rational_convolution 20
  have h21 := rational_convolution 21
  have h22 := rational_convolution 22
  norm_num [rationalKernel, Finset.sum_range_succ, oddFactorial, Finset.prod_range_succ,
    Nat.factorial, four_theta, five_theta, genus6_theta, genus7_theta] at h20 h21 h22
  repeat' constructor
  all_goals linarith

theorem inverse_8 :
    PowerSeries.coeff 20 ((Bessel.K 0)⁻¹) = 20504534628406556573233443388891 /
      751994935604099297230320009342973440000000000 * ρ ^ 20 ∧
    PowerSeries.coeff 21 ((Bessel.K 0)⁻¹) = 3342730069684120811652882591487741 /
      604973089375901483719090353698155378176000000000 * ρ ^ 21 ∧
    PowerSeries.coeff 22 ((Bessel.K 0)⁻¹) = 22256729848336009246732182756923251 /
      19877687222351048750770111621510819568640000000000 * ρ ^ 22 := by
  norm_num [Bessel.K_inv_theta, theta_rational, genus8_theta]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
