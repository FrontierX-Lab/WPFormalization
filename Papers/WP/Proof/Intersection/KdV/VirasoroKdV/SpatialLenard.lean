import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.TimeSums
import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.ResolventResidual

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

abbrev spatialDerivative : Derivation ℚ TimeSeries TimeSeries := MvPowerSeries.pderiv 0

theorem spatialDerivative_formalEvolutionHom (p : Jet) :
    spatialDerivative (formalEvolutionHom topologicalInitialJet p) =
      formalEvolutionHom topologicalInitialJet (dx p) := by
  rw [pderiv_formalEvolutionHom, kdvEvolution_zero]

theorem iterate_spatialDerivative_formalEvolutionHom (p : Jet) (k : ℕ) :
    (spatialDerivative : TimeSeries → TimeSeries)^[k]
      (formalEvolutionHom topologicalInitialJet p) =
      formalEvolutionHom topologicalInitialJet ((dx : Jet → Jet)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih,
      spatialDerivative_formalEvolutionHom, Function.iterate_succ_apply']

theorem formalEvolutionHom_C (a : ℚ) :
    formalEvolutionHom topologicalInitialJet (C a) = MvPowerSeries.C a :=
  (formalEvolutionHom topologicalInitialJet).commutes a

theorem scaled_lenardDensity (n : ℕ) :
    (lenardScale n : ℚ) • lenardDensity n = resolventCoefficient n := by
  rw [lenardDensity, smul_eq_C_mul]
  have hn : (lenardScale n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lenardScale_pos n)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]

/-- Double-factorial scaled derivatives of the constructed actual potential. -/
def weightedTauGradient (n : ℕ) : TimeSeries :=
  (lenardScale (n+1) : ℚ) • tauGradient n

theorem spatialDerivative_weightedTauGradient (n : ℕ) :
    spatialDerivative (weightedTauGradient n) =
      formalEvolutionHom topologicalInitialJet (resolventCoefficient (n+1)) := by
  rw [weightedTauGradient, Derivation.map_smul, pderiv_tauGradient,
    formalTauHessian_zero_left, firstTauRow, ← map_smul, scaled_lenardDensity]

/-- Twice the operator D of Buryak Appendix A, in the normalization ε=1. -/
def formalLenardOperator (f : TimeSeries) : TimeSeries :=
  2*formalEvolutionHom topologicalInitialJet (X 0)*spatialDerivative f +
    formalEvolutionHom topologicalInitialJet (X 1)*f +
    MvPowerSeries.C (1/4)*(spatialDerivative : TimeSeries → TimeSeries)^[3] f

theorem formalLenardOperator_observable (p : Jet) :
    formalLenardOperator (formalEvolutionHom topologicalInitialJet p) =
      formalEvolutionHom topologicalInitialJet
        (2*X 0*dx p + X 1*p + C (1/4)*(dx : Jet → Jet)^[3] p) := by
  simp only [formalLenardOperator, spatialDerivative_formalEvolutionHom,
    iterate_spatialDerivative_formalEvolutionHom, map_add, map_mul, map_ofNat,
    formalEvolutionHom_C]

theorem resolventCoefficient_lenard_operator (n : ℕ) :
    2*X 0*dx (resolventCoefficient n) + X 1*resolventCoefficient n +
      C (1/4)*(dx : Jet → Jet)^[3] (resolventCoefficient n) =
      dx (resolventCoefficient (n+1)) := by
  apply MvPolynomial.funext
  intro x
  have h := congrArg (eval x) (resolventCoefficient_lenard n)
  simp only [map_add, map_mul, map_ofNat, eval_C] at h ⊢
  linear_combination -h/4

/-- Uniform KdV recursion on the actual weighted gradient; no hierarchy premise. -/
theorem weightedTauGradient_lenard (n : ℕ) :
    formalLenardOperator (spatialDerivative (weightedTauGradient n)) =
      spatialDerivative (spatialDerivative (weightedTauGradient (n+1))) := by
  rw [spatialDerivative_weightedTauGradient, formalLenardOperator_observable,
    resolventCoefficient_lenard_operator, spatialDerivative_weightedTauGradient,
    spatialDerivative_formalEvolutionHom]

end WP.Analysis.DifferentialPolynomials
