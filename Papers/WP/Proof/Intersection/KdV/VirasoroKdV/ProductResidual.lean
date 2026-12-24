import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.GradientProducts

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

def virasoroGradientProduct (n : ℕ) : TimeSeries :=
  antiSum n (fun i j => weightedTauGradient i*weightedTauGradient j)

theorem spatialDerivative_twice_weightedTauGradient_zero :
    spatialDerivative (spatialDerivative (weightedTauGradient 0)) =
      formalEvolutionHom topologicalInitialJet (MvPolynomial.X 1) := by
  rw [spatialDerivative_weightedTauGradient, resolventCoefficient_one,
    spatialDerivative_formalEvolutionHom, dx_X]

/-- The entire product contribution is reduced uniformly, preserving the
ordered separating sum and both boundary contributions. -/
theorem virasoroGradientProduct_spatial_recursion (n : ℕ) :
    2*(formalLenardOperator (spatialDerivative (virasoroGradientProduct n)) -
      spatialDerivative (spatialDerivative (virasoroGradientProduct (n+1)))) =
      -4*formalEvolutionHom topologicalInitialJet (MvPolynomial.X 1)*weightedTauGradient n +
      antiSum n (fun i j =>
        8*formalEvolutionHom topologicalInitialJet (MvPolynomial.X 0)*
          spatialDerivative (weightedTauGradient i)*spatialDerivative (weightedTauGradient j) +
        2*spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient i)))*
          spatialDerivative (weightedTauGradient j) +
        2*spatialDerivative (weightedTauGradient i)*
          spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient j))) +
        3*spatialDerivative (spatialDerivative (weightedTauGradient i))*
          spatialDerivative (spatialDerivative (weightedTauGradient j))) -
      4*antiSum (n+1) (fun i j =>
        spatialDerivative (weightedTauGradient i)*spatialDerivative (weightedTauGradient j)) := by
  have hp : 2*formalLenardOperator (spatialDerivative (virasoroGradientProduct n)) =
      antiSum n (fun i j => 2*formalLenardOperator
        (spatialDerivative (weightedTauGradient i*weightedTauGradient j))) := by
    rw [virasoroGradientProduct, spatialDerivative_antiSum,
      formalLenardOperator_antiSum, antiSum_mul_left]
  simp only [lenard_gradient_product, antiSum_add] at hp
  have hs := antiSum_swap n (fun i j =>
    2*weightedTauGradient j*spatialDerivative (spatialDerivative (weightedTauGradient (i+1))))
  rw [hs] at hp
  have he := antiSum_succ_right n (fun i j =>
    weightedTauGradient i*spatialDerivative (spatialDerivative (weightedTauGradient j)))
  rw [spatialDerivative_twice_weightedTauGradient_zero] at he
  simp only [virasoroGradientProduct] at hp ⊢
  rw [spatialDerivative_twice_antiProduct]
  simp only [antiSum_add]
  have hmul : antiSum n (fun i j =>
      2*weightedTauGradient i*spatialDerivative (spatialDerivative (weightedTauGradient (j+1)))) =
      2*antiSum n (fun i j =>
        weightedTauGradient i*spatialDerivative (spatialDerivative (weightedTauGradient (j+1)))) := by
    simp only [mul_assoc, antiSum_mul_left]
  rw [hmul] at hp
  linear_combination hp-4*he

end WP.Analysis.DifferentialPolynomials
