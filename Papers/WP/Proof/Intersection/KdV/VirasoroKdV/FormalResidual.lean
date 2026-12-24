import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.ProductResidual

noncomputable section
open MvPolynomial
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

theorem sum_fin_shifted_eq_antiSum {A : Type*} [AddCommMonoid A]
    (f : ℕ → ℕ → A) (n : ℕ) :
    (∑ i : Fin n, f (i+1) (n-i)) = antiSum n (fun i j => f (i+1) (j+1)) := by
  unfold antiSum
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  omega

theorem formalEvolutionHom_antiSum (n : ℕ) (f : ℕ → ℕ → Jet) :
    formalEvolutionHom topologicalInitialJet (antiSum n f) =
      antiSum n (fun i j => formalEvolutionHom topologicalInitialJet (f i j)) := by
  simp only [antiSum, map_sum]

/-- The all-index algebraic Virasoro remainder vanishes after actual substitution. -/
theorem formalVirasoroResidual_eq_zero (n : ℕ) :
    16*formalEvolutionHom topologicalInitialJet (X 0)*spatialDerivative (weightedTauGradient n) +
      2*spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient n))) -
      8*spatialDerivative (weightedTauGradient (n+1)) +
      8*formalEvolutionHom topologicalInitialJet (X 0)*antiSum n (fun i j =>
        spatialDerivative (weightedTauGradient i)*spatialDerivative (weightedTauGradient j)) +
      2*antiSum n (fun i j => spatialDerivative (weightedTauGradient i)*
        spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient j)))) -
      antiSum n (fun i j => spatialDerivative (spatialDerivative (weightedTauGradient i))*
        spatialDerivative (spatialDerivative (weightedTauGradient j))) -
      4*antiSum (n+1) (fun i j =>
        spatialDerivative (weightedTauGradient i)*spatialDerivative (weightedTauGradient j)) = 0 := by
  have h := resolventVirasoroResidual_eq_zero n
  rw [resolventVirasoroResidual,
    sum_fin_shifted_eq_antiSum (fun a b => resolventCoefficient a*resolventCoefficient b) n,
    sum_fin_shifted_eq_antiSum (fun a b => resolventCoefficient a*
      (dx : Jet → Jet)^[2] (resolventCoefficient b)) n,
    sum_fin_shifted_eq_antiSum (fun a b => dx (resolventCoefficient a)*
      dx (resolventCoefficient b)) n,
    sum_fin_shifted_eq_antiSum (fun a b => resolventCoefficient a*resolventCoefficient b) (n+1)] at h
  have he := congrArg (formalEvolutionHom topologicalInitialJet) h
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    map_add, map_sub, map_mul, map_ofNat, map_zero, formalEvolutionHom_antiSum,
    ← spatialDerivative_formalEvolutionHom, ← spatialDerivative_weightedTauGradient] at he
  exact he

end WP.Analysis.DifferentialPolynomials
