import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.FormalResidual
import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.StringKernel

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- Exactly `2^(n+2) (L_n exp(F))/exp(F)` for the constructed potential.
The doubled normalization keeps the finite quadratic sums integral. -/
def virasoroResidual (n : ℕ) : TimeSeries :=
  2*virasoroLinear n + virasoroHessian n + virasoroGradientProduct n +
    MvPowerSeries.C (if n = 0 then 1/4 else 0)

theorem spatialDerivative_two_mul (f : TimeSeries) :
    spatialDerivative (2*f) = 2*spatialDerivative f := by
  simp only [two_mul, map_add]

theorem formalLenardOperator_two_mul (f : TimeSeries) :
    formalLenardOperator (2*f) = 2*formalLenardOperator f := by
  simp only [two_mul, formalLenardOperator_add]

theorem spatialDerivative_virasoroResidual (n : ℕ) :
    spatialDerivative (virasoroResidual n) =
      2*spatialDerivative (virasoroLinear n) + spatialDerivative (virasoroHessian n) +
      spatialDerivative (virasoroGradientProduct n) := by
  simp only [virasoroResidual, map_add, spatialDerivative_two_mul,
    MvPowerSeries.pderiv_C, add_zero]

/-- The full all-index spatial Virasoro recurrence on the actual potential.
This is the exact normalized content of Buryak Appendix A, Lemma A.1,
proved from the constructed hierarchy and the quadratic resolvent identity. -/
theorem virasoroResidual_spatial_recursion (n : ℕ) :
    formalLenardOperator (spatialDerivative (virasoroResidual n)) =
      spatialDerivative (spatialDerivative (virasoroResidual (n+1))) := by
  have hA := virasoroLinear_spatial_recursion n
  have hH := virasoroHessian_spatial_recursion n
  have hP := virasoroGradientProduct_spatial_recursion n
  have hQ := formalVirasoroResidual_eq_zero n
  have ht : 2*(formalLenardOperator (spatialDerivative (virasoroResidual n)) -
      spatialDerivative (spatialDerivative (virasoroResidual (n+1)))) = 0 := by
    rw [spatialDerivative_virasoroResidual, formalLenardOperator_add,
      formalLenardOperator_add, formalLenardOperator_two_mul,
      spatialDerivative_virasoroResidual]
    simp only [map_add, spatialDerivative_two_mul]
    simp only [antiSum_add, mul_assoc, antiSum_mul_left,
      Function.iterate_succ_apply', Function.iterate_zero_apply] at hA hH hP hQ
    linear_combination 4*hA+2*hH+hP+hQ
  have htwo : (2 : TimeSeries) ≠ 0 := by
    intro h
    have he : (2 : ℚ) = 0 := MvPowerSeries.C_injective
      (by simpa only [map_ofNat, map_zero] using h)
    norm_num at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left htwo)

end WP.Analysis.DifferentialPolynomials
