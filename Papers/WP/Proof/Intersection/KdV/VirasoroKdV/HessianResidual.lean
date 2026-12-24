import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.AntiSums

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

def virasoroHessian (n : ℕ) : TimeSeries := antiSum n weightedTauHessian

/-- Uniform recursion for the Hessian contribution to the Virasoro constraint. -/
theorem virasoroHessian_spatial_recursion (n : ℕ) :
    formalLenardOperator (spatialDerivative (virasoroHessian n)) -
      spatialDerivative (spatialDerivative (virasoroHessian (n+1))) =
      -spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient n))) -
      antiSum n (fun i j =>
        2*spatialDerivative (spatialDerivative (weightedTauGradient i))*
          spatialDerivative (spatialDerivative (weightedTauGradient j)) +
        spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient i)))*
          spatialDerivative (weightedTauGradient j)) := by
  rw [virasoroHessian, spatialDerivative_antiSum, formalLenardOperator_antiSum]
  simp only [weightedTauHessian_lenard, antiSum_sub]
  rw [virasoroHessian, antiSum_succ_right, map_add, map_add]
  simp only [spatialDerivative_antiSum, weightedTauHessian_zero_right, antiSum_add]
  abel

end WP.Analysis.DifferentialPolynomials
