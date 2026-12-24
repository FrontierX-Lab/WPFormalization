import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.LinearResidual
import Papers.WP.Proof.Intersection.KdV.TimeShiftKernel.Kernel

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- Time differentiation scaled by the exact odd double factorial. -/
def weightedTimeDerivative (i : ℕ) : Derivation ℚ TimeSeries TimeSeries :=
  (lenardScale (i+1) : ℚ) • MvPowerSeries.pderiv i

@[simp] theorem weightedTimeDerivative_zero : weightedTimeDerivative 0 = spatialDerivative := by
  simp [weightedTimeDerivative, lenardScale, spatialDerivative]

theorem weightedTimeDerivative_spatial_commute (i : ℕ) (f : TimeSeries) :
    weightedTimeDerivative i (spatialDerivative f) =
      spatialDerivative (weightedTimeDerivative i f) := by
  simp only [weightedTimeDerivative, Derivation.smul_apply, Derivation.map_smul]
  rw [timeSeries_pderiv_comm]

theorem weightedTimeDerivative_iterate_spatial (i k : ℕ) (f : TimeSeries) :
    weightedTimeDerivative i ((spatialDerivative : TimeSeries → TimeSeries)^[k] f) =
      (spatialDerivative : TimeSeries → TimeSeries)^[k] (weightedTimeDerivative i f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', weightedTimeDerivative_spatial_commute,
      ih, Function.iterate_succ_apply']

theorem weightedTimeDerivative_potential (i : ℕ) :
    weightedTimeDerivative i topologicalTauPotential = weightedTauGradient i := by
  simp only [weightedTimeDerivative, Derivation.smul_apply,
    pderiv_topologicalTauPotential, weightedTauGradient]

/-- Double-factorial scaled actual Hessian. -/
def weightedTauHessian (i j : ℕ) : TimeSeries :=
  weightedTimeDerivative i (weightedTauGradient j)

theorem weightedTauHessian_symm (i j : ℕ) :
    weightedTauHessian i j = weightedTauHessian j i := by
  simp only [weightedTauHessian, weightedTauGradient, Derivation.map_smul,
    weightedTimeDerivative, Derivation.smul_apply, pderiv_tauGradient]
  rw [formalTauHessian_symm i j]
  exact smul_comm _ _ _

theorem weightedTauHessian_zero_right (i : ℕ) :
    weightedTauHessian i 0 = spatialDerivative (weightedTauGradient i) := by
  rw [weightedTauHessian_symm, weightedTauHessian, weightedTimeDerivative_zero]

theorem weightedTimeDerivative_potential_u (i : ℕ) :
    weightedTimeDerivative i (formalEvolutionHom topologicalInitialJet (MvPolynomial.X 0)) =
      spatialDerivative (spatialDerivative (weightedTauGradient i)) := by
  rw [spatialDerivative_weightedTauGradient, spatialDerivative_formalEvolutionHom]
  simp only [weightedTimeDerivative, Derivation.smul_apply, pderiv_formalEvolutionHom,
    kdvEvolution, evolution_X, Function.iterate_zero_apply]
  rw [← map_smul, ← Derivation.map_smul, scaled_lenardDensity]

theorem weightedTimeDerivative_potential_ux (i : ℕ) :
    weightedTimeDerivative i (formalEvolutionHom topologicalInitialJet (MvPolynomial.X 1)) =
      spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient i))) := by
  have h : formalEvolutionHom topologicalInitialJet (MvPolynomial.X 1) =
      spatialDerivative (formalEvolutionHom topologicalInitialJet (MvPolynomial.X 0)) := by
    rw [spatialDerivative_formalEvolutionHom, dx_X]
  rw [h, weightedTimeDerivative_spatial_commute, weightedTimeDerivative_potential_u]

/-- The variation of the Lenard operator is computed on the actual solution. -/
theorem weightedTimeDerivative_formalLenardOperator (i : ℕ) (f : TimeSeries) :
    weightedTimeDerivative i (formalLenardOperator f) =
      formalLenardOperator (weightedTimeDerivative i f) +
      2*spatialDerivative (spatialDerivative (weightedTauGradient i))*spatialDerivative f +
      spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient i)))*f := by
  have h2 : weightedTimeDerivative i (2 : TimeSeries) = 0 :=
    (weightedTimeDerivative i).map_natCast 2
  have hC : weightedTimeDerivative i (MvPowerSeries.C (1/4 : ℚ)) = 0 := by
    simp [weightedTimeDerivative]
  simp only [formalLenardOperator, map_add, Derivation.leibniz,
    smul_eq_mul, h2, hC, mul_zero, add_zero,
    weightedTimeDerivative_potential_u, weightedTimeDerivative_potential_ux,
    weightedTimeDerivative_spatial_commute, weightedTimeDerivative_iterate_spatial]
  ring

/-- The exact differentiated hierarchy relation, for arbitrary two time indices. -/
theorem weightedTauHessian_lenard (i j : ℕ) :
    formalLenardOperator (spatialDerivative (weightedTauHessian i j)) =
      spatialDerivative (spatialDerivative (weightedTauHessian i (j+1))) -
      2*spatialDerivative (spatialDerivative (weightedTauGradient i))*
        spatialDerivative (spatialDerivative (weightedTauGradient j)) -
      spatialDerivative (spatialDerivative (spatialDerivative (weightedTauGradient i)))*
        spatialDerivative (weightedTauGradient j) := by
  have h := congrArg (weightedTimeDerivative i) (weightedTauGradient_lenard j)
  rw [weightedTimeDerivative_formalLenardOperator] at h
  simp only [weightedTimeDerivative_spatial_commute] at h
  simp only [weightedTauHessian]
  linear_combination h

end WP.Analysis.DifferentialPolynomials
