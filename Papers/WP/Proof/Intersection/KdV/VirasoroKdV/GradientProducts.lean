import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.HessianResidual

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The third-order product rule together with the actual Lenard equations. -/
theorem lenard_gradient_product (i j : ℕ) :
    2*formalLenardOperator (spatialDerivative (weightedTauGradient i*weightedTauGradient j)) =
      2*weightedTauGradient i*spatialDerivative (spatialDerivative (weightedTauGradient (j+1))) +
      2*weightedTauGradient j*spatialDerivative (spatialDerivative (weightedTauGradient (i+1))) +
      8*formalEvolutionHom topologicalInitialJet (MvPolynomial.X 0)*
        spatialDerivative (weightedTauGradient i)*spatialDerivative (weightedTauGradient j) +
      2*spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient i)))*
        spatialDerivative (weightedTauGradient j) +
      2*spatialDerivative (weightedTauGradient i)*
        spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient j))) +
      3*spatialDerivative (spatialDerivative (weightedTauGradient i))*
        spatialDerivative (spatialDerivative (weightedTauGradient j)) := by
  have hi := weightedTauGradient_lenard i
  have hj := weightedTauGradient_lenard j
  simp only [formalLenardOperator, Function.iterate_succ_apply', Function.iterate_zero_apply,
    Derivation.leibniz, smul_eq_mul, map_add] at hi hj ⊢
  linear_combination 2*weightedTauGradient j*hi + 2*weightedTauGradient i*hj +
    (2*spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient i)))*
        spatialDerivative (weightedTauGradient j) +
      2*spatialDerivative (weightedTauGradient i)*
        spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient j))) +
      3*spatialDerivative (spatialDerivative (weightedTauGradient i))*
        spatialDerivative (spatialDerivative (weightedTauGradient j))) * four_mul_quarter_times

/-- Twice differentiating an ordered product convolution. -/
theorem spatialDerivative_twice_antiProduct (n : ℕ) (f : ℕ → TimeSeries) :
    spatialDerivative (spatialDerivative (antiSum n (fun i j => f i*f j))) =
      2*antiSum n (fun i j => f i*spatialDerivative (spatialDerivative (f j))) +
      2*antiSum n (fun i j => spatialDerivative (f i)*spatialDerivative (f j)) := by
  simp only [spatialDerivative_antiSum, Derivation.leibniz, smul_eq_mul, map_add,
    antiSum_add]
  have ha := antiSum_swap n (fun i j => f j*spatialDerivative (spatialDerivative (f i)))
  have hb := antiSum_swap n (fun i j => spatialDerivative (f j)*spatialDerivative (f i))
  rw [ha, hb]
  ring

end WP.Analysis.DifferentialPolynomials
