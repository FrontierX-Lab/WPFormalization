import Papers.WP.Proof.Intersection.NormalizedTau

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

/-- Agreement of the all-order construction with the second nontrivial density. -/
theorem lenardDensity_three : lenardDensity 3 = densityThree := by
  have h := lenardDensity_recursion 2
  rw [lenardDensity_two, ← lenard_densityTwo] at h
  norm_num at h
  have hd : dx (lenardDensity 3) = kdvTwo := h
  apply sub_eq_zero.mp
  apply eq_zero_of_dx_eq_zero_of_eval_zero
  · rw [map_sub, hd, dx_densityThree, sub_self]
  · change zeroJetEval (lenardDensity 3-densityThree) = 0
    rw [map_sub, zeroJetEval_lenardDensity 3 (by omega)]
    simp [zeroJetEval, densityThree]

/-- The integration constants are computed from the actual normalized densities. -/
def tauLinearCoeff (k : ℕ) : ℚ := eval topologicalInitialJet (lenardDensity (k+2))

@[simp] theorem tauLinearCoeff_zero : tauLinearCoeff 0 = 0 := by
  simp [tauLinearCoeff, lenardDensity_two, densityTwo, topologicalInitialJet]

@[simp] theorem tauLinearCoeff_one : tauLinearCoeff 1 = 1/24 := by
  norm_num [tauLinearCoeff, lenardDensity_three, densityThree, topologicalInitialJet]

/-- The full gradient, obtained by integrating each closed Hessian column. -/
def tauGradient (n : ℕ) : TimeSeries :=
  formalPrimitive (fun m => formalTauHessian m n) + MvPowerSeries.C (tauLinearCoeff n)

theorem pderiv_tauGradient (i n : ℕ) :
    MvPowerSeries.pderiv i (tauGradient n) = formalTauHessian i n := by
  rw [tauGradient, map_add,
    pderiv_formalPrimitive _ (fun k m => formalTauHessian_closed k m n),
    MvPowerSeries.pderiv_C, add_zero]

theorem tauGradient_closed (i j : ℕ) :
    MvPowerSeries.pderiv i (tauGradient j) = MvPowerSeries.pderiv j (tauGradient i) := by
  rw [pderiv_tauGradient, pderiv_tauGradient, formalTauHessian_symm]

/-- An actual full formal tau potential, with fixed constant and linear coefficients. -/
def topologicalTauPotential : TimeSeries := formalPrimitive tauGradient

theorem pderiv_topologicalTauPotential (j : ℕ) :
    MvPowerSeries.pderiv j topologicalTauPotential = tauGradient j :=
  pderiv_formalPrimitive tauGradient tauGradient_closed j

theorem topologicalTauPotential_hessian (i j : ℕ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j topologicalTauPotential) =
      formalTauHessian i j := by
  rw [pderiv_topologicalTauPotential, pderiv_tauGradient]

@[simp] theorem coeff_zero_topologicalTauPotential :
    MvPowerSeries.coeff 0 topologicalTauPotential = 0 := coeff_zero_formalPrimitive _

theorem coeff_zero_tauGradient (j : ℕ) :
    MvPowerSeries.coeff 0 (tauGradient j) = tauLinearCoeff j := by
  rw [tauGradient, map_add, coeff_zero_formalPrimitive, MvPowerSeries.coeff_zero_C, zero_add]

theorem pderiv_zero_topologicalTauPotential :
    MvPowerSeries.pderiv 0 topologicalTauPotential = spatialTauDerivative := by
  apply formalPrimitive_unique firstTauRow firstTauRow_closed
  · intro k
    rw [topologicalTauPotential_hessian, formalTauHessian_zero_right]
  · rw [pderiv_topologicalTauPotential, coeff_zero_tauGradient, tauLinearCoeff_zero]

theorem pderiv_zero_twice_topologicalTauPotential :
    MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 0 topologicalTauPotential) =
      topologicalKdVSolution := by
  rw [pderiv_zero_topologicalTauPotential, pderiv_zero_spatialTauDerivative]

/-- Every first-row KdV tau equation is instantiated on the constructed potential. -/
theorem topologicalTauPotential_first_row (k : ℕ) :
    MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv k topologicalTauPotential) =
      formalEvolutionHom topologicalInitialJet (lenardDensity (k+1)) := by
  rw [topologicalTauPotential_hessian, formalTauHessian_zero_left]
  rfl

theorem topologicalTauPotential_one_point (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single k 1) topologicalTauPotential = tauLinearCoeff k := by
  have h := congrArg (MvPowerSeries.coeff 0) (pderiv_topologicalTauPotential k)
  simpa only [MvPowerSeries.coeff_pderiv, Finsupp.zero_apply, Nat.cast_zero, zero_add,
    mul_one, coeff_zero_tauGradient] using h

theorem topologicalTauPotential_genus_one_base :
    MvPowerSeries.coeff (Finsupp.single 1 1) topologicalTauPotential = 1/24 := by
  rw [topologicalTauPotential_one_point, tauLinearCoeff_one]

end WP.Analysis.DifferentialPolynomials
