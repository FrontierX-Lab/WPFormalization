import Papers.WP.Proof.Intersection.TranslationHessian

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

@[simp] theorem coeff_zero_shiftedTimes (f : ℕ → TimeSeries) :
    MvPowerSeries.coeff 0 (shiftedTimes f) = 0 := by
  simp only [coeff_shiftedTimes, Finsupp.support_zero, Finset.sum_empty]

@[simp] theorem coeff_zero_formalTauHessian (m n : ℕ) :
    MvPowerSeries.coeff 0 (formalTauHessian m n) =
      eval topologicalInitialJet (tauOmega m n) := by
  rw [formalTauHessian, formalEvolutionHom_apply, coeff_zero_formalEvolution]

theorem pderiv_string_linear (k j : ℕ) :
    MvPowerSeries.pderiv k (if j = 0 then (MvPowerSeries.X 0 : TimeSeries) else 0) =
      if k = 0 ∧ j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 0
    · subst k; simp
    · simp [hk, MvPowerSeries.pderiv_X_of_ne (Ne.symm hk)]
  · simp [hj]

/-- The chosen actual linear coefficients fix every integration constant in the
first derivative of the full string equation. -/
theorem tauGradient_string (j : ℕ) :
    formalTauHessian 0 j = shiftedEntry tauGradient j +
      shiftedTimes (fun k => formalTauHessian k j) +
      (if j = 0 then MvPowerSeries.X 0 else 0) := by
  apply MvPowerSeries.pderiv.ext
  · intro k
    rw [formalTauHessian_closed k 0 j, formalTauHessian_string]
    simp only [map_add, pderiv_shiftedEntry, pderiv_tauGradient, pderiv_shiftedTimes,
      pderiv_string_linear]
    have hfun : (fun i => MvPowerSeries.pderiv k (formalTauHessian i j)) =
        (fun i => MvPowerSeries.pderiv i (formalTauHessian k j)) :=
      funext (fun i => formalTauHessian_closed k i j)
    rw [hfun]
    abel
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [map_add, map_add, coeff_zero_shiftedTimes, add_zero,
      coeff_zero_formalTauHessian, tauOmega_zero_left]
    cases j with
    | zero => simp [shiftedEntry, lenardDensity_one, topologicalInitialJet]
    | succ j => simp [shiftedEntry, coeff_zero_tauGradient, tauLinearCoeff]

end WP.Analysis.DifferentialPolynomials
