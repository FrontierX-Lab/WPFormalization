import Papers.WP.Proof.Intersection.KdV.CoefficientKdV.DescendantRecursion

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The integrated first KdV identity holds on the actual constructed potential. -/
theorem topologicalTauPotential_integrated_first_kdv :
    MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 1 topologicalTauPotential) =
      MvPowerSeries.C (1/2)*(MvPowerSeries.pderiv 0
        (MvPowerSeries.pderiv 0 topologicalTauPotential))^2 +
      MvPowerSeries.C (1/12)*(spatialDerivative : TimeSeries → TimeSeries)^[4]
        topologicalTauPotential := by
  rw [topologicalTauPotential_first_row, lenardDensity_two]
  simp only [densityTwo, map_add, map_mul, map_pow, formalEvolutionHom_C,
    formalEvolutionHom_X, Function.iterate_succ_apply', Function.iterate_zero_apply,
    pderiv_zero_twice_topologicalTauPotential]
  rfl

theorem labelledCoefficient_spatial_iterate (L : List ℤ) (k : ℕ) (f : TimeSeries) :
    labelledCoefficient L ((spatialDerivative : TimeSeries → TimeSeries)^[k] f) =
      labelledCoefficient (List.replicate k (0:ℤ)++L) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, labelledCoefficient_pderiv]
    simp [List.replicate_succ]

/-- Genuine KdV for every labelled descendant tail of the constructed potential.
Genus is not yet selected in this statement; the product is the exact original
ordered subset convolution. -/
theorem tauCorrelator_first_kdv (L : List ℤ) :
    tauCorrelator (1::0::L) =
      tauCorrelator (List.replicate 4 0++L)/12 +
      (1/2:ℝ)*WP.descendantConvolution
        (fun I => tauCorrelator (0::0::I)) (fun I => tauCorrelator (0::0::I)) L := by
  have h := congrArg (labelledCoefficient L) topologicalTauPotential_integrated_first_kdv
  rw [labelledCoefficient_twoPartials, labelledCoefficient_add,
    labelledCoefficient_C_mul, labelledCoefficient_C_mul, pow_two,
    labelledCoefficient_mul, labelledCoefficient_spatial_iterate] at h
  simp only [labelledCoefficient_twoPartials] at h
  change tauCorrelator (0::1::L) =
    ((1/2:ℚ):ℝ)*WP.descendantConvolution
      (fun I => tauCorrelator (0::0::I)) (fun I => tauCorrelator (0::0::I)) L +
    ((1/12:ℚ):ℝ)*tauCorrelator (List.replicate 4 0++L) at h
  have hp : tauCorrelator (0::1::L) = tauCorrelator (1::0::L) :=
    tauCorrelator_perm (List.Perm.swap _ _ _)
  rw [hp] at h
  norm_num at h ⊢
  linear_combination h

end WP.Analysis.DifferentialPolynomials
