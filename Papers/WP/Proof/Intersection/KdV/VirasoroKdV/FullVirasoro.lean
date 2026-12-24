import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.StringBase
import Papers.WP.Proof.Intersection.KdV.VirasoroSpatialBase

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

theorem virasoro_central_lower (n : ℕ) :
    MvPowerSeries.C (if n=0 then (1:ℚ) else 0) =
      (2*(n:ℚ)+4) • (MvPowerSeries.C (if n=0 then (1/4:ℚ) else 0) : TimeSeries) := by
  cases n with
  | zero =>
    norm_num only [Nat.cast_zero, mul_zero, zero_add, ite_true, map_one]
    rw [Algebra.smul_def]
    change (1 : TimeSeries) = MvPowerSeries.C (4:ℚ)*MvPowerSeries.C (1/4:ℚ)
    rw [← map_mul]
    norm_num
  | succ n => simp

theorem stringDerivation_two_mul (f : TimeSeries) :
    stringDerivation (2*f) = 2*stringDerivation f := by simp only [two_mul, map_add]

theorem smul_two_mul_times (a : ℚ) (f : TimeSeries) :
    a • (2*f) = 2*(a • f) := by simp only [two_mul, smul_add]

/-- All-index string lowering for the complete, exactly normalized residual. -/
theorem stringDerivation_virasoroResidual_succ (n : ℕ) :
    stringDerivation (virasoroResidual (n+1)) = (2*(n:ℚ)+4) • virasoroResidual n := by
  simp only [virasoroResidual, map_add, stringDerivation_C, add_zero,
    stringDerivation_two_mul, stringDerivation_virasoroLinear_succ,
    stringDerivation_virasoroHessian, stringDerivation_virasoroGradientProduct]
  rw [virasoro_central_lower]
  simp only [smul_add, smul_two_mul_times]
  ring

theorem virasoroResidual_zero : virasoroResidual 0 = 2*virasoroLinear 0+MvPowerSeries.C (1/4) := by
  simp [virasoroResidual, virasoroHessian, virasoroGradientProduct]

theorem stringDerivation_virasoroResidual_zero : stringDerivation (virasoroResidual 0) = 0 := by
  rw [virasoroResidual_zero, map_add, stringDerivation_two_mul,
    stringDerivation_virasoroLinear_zero, stringDerivation_C]
  ring

theorem spatialDerivative_twice_virasoroResidual_zero :
    spatialDerivative (spatialDerivative (virasoroResidual 0)) = 0 := by
  rw [virasoroResidual_zero, map_add, spatialDerivative_two_mul,
    MvPowerSeries.pderiv_C, add_zero, spatialDerivative_two_mul,
    virasoroLinear_zero_spatial_twice, mul_zero]

/-- Every Virasoro constraint holds on the actually constructed tau potential.
There are no KdV/string/Virasoro premises and no finite-index cutoff. -/
theorem topologicalTauPotential_virasoro (n : ℕ) : virasoroResidual n = 0 :=
  virasoro_family_eq_zero virasoroResidual stringDerivation_virasoroResidual_zero
    spatialDerivative_twice_virasoroResidual_zero virasoroResidual_spatial_recursion
    stringDerivation_virasoroResidual_succ n

end WP.Analysis.DifferentialPolynomials
