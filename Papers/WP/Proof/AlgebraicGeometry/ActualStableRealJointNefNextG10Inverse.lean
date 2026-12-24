import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidG9

/-! Genus 10. Restore the next coefficients of the inverse kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem kernel_to_9 :
    realCoeff (barK 0) 21 = -1 / 28808242351233403986623350176102637056000000000 * ρ ^ 21 ∧
    realCoeff (barK 0) 22 = 1 / 28520159927721069946757116674341610685440000000000 * ρ ^ 22 ∧
    realCoeff (barK 0) 23 = -1 / 30830292881866476612444443124963281150960640000000000 * ρ ^ 23
      := by
  norm_num [← Bessel.K_base, Bessel.K_coeff, oddFactorial, Finset.prod_range_succ, Nat.factorial]
  repeat' constructor
  all_goals ring

theorem genus9_theta :
    rationalTheta 23 = 4204720064739945338027515648494601 /
      18531532487597561578307619590240401413120000000000 ∧
    rationalTheta 24 = 789453341324662409540561918158225679892869 / (1717000671176907 * 10 ^ 43
      + 8155002559265154550538592999628800000000000) ∧
    rationalTheta 25 = 11147697225254007513111810575214137741411 / (119646200615947 * 10 ^ 43 +
      4224375743948793575014906480517120000000000) := by
  have h23 := rational_convolution 23
  have h24 := rational_convolution 24
  have h25 := rational_convolution 25
  norm_num [rationalKernel, Finset.sum_range_succ, oddFactorial, Finset.prod_range_succ,
    Nat.factorial, four_theta, five_theta, genus6_theta, genus7_theta, genus8_theta]
    at h23 h24 h25
  repeat' constructor
  all_goals linarith

theorem inverse_9 :
    PowerSeries.coeff 23 ((Bessel.K 0)⁻¹) = 4204720064739945338027515648494601 /
      18531532487597561578307619590240401413120000000000 * ρ ^ 23 ∧
    PowerSeries.coeff 24 ((Bessel.K 0)⁻¹) = 789453341324662409540561918158225679892869 /
      (1717000671176907 * 10 ^ 43 + 8155002559265154550538592999628800000000000) * ρ ^ 24 ∧
    PowerSeries.coeff 25 ((Bessel.K 0)⁻¹) = 11147697225254007513111810575214137741411 /
      (119646200615947 * 10 ^ 43 + 4224375743948793575014906480517120000000000) * ρ ^ 25 := by
  norm_num [Bessel.K_inv_theta, theta_rational, genus9_theta]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
