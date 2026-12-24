import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.LenardTimeSums

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The first-order part of `2^(n+1) (L_n exp(F))/exp(F)`, expressed using
actual double-factorial scaled derivatives of the constructed potential. -/
def virasoroLinear (n : ℕ) : TimeSeries :=
  timesSum (fun i => MvPowerSeries.C ((lenardScale i : ℚ)⁻¹)*weightedTauGradient (i+n)) -
    weightedTauGradient (n+1)

theorem spatialDerivative_virasoroLinear (n : ℕ) :
    spatialDerivative (virasoroLinear n) = weightedTauGradient n +
      timesSum (fun i => MvPowerSeries.C ((lenardScale i : ℚ)⁻¹)*
        spatialDerivative (weightedTauGradient (i+n))) -
      spatialDerivative (weightedTauGradient (n+1)) := by
  simp only [virasoroLinear, map_sub, spatialDerivative_timesSum,
    spatialDerivative_C_mul, lenardScale_zero, Nat.cast_one, inv_one, map_one,
    zero_add, one_mul]

theorem spatialDerivative_twice_virasoroLinear (n : ℕ) :
    spatialDerivative (spatialDerivative (virasoroLinear n)) =
      2*spatialDerivative (weightedTauGradient n) +
      timesSum (fun i => MvPowerSeries.C ((lenardScale i : ℚ)⁻¹)*
        spatialDerivative (spatialDerivative (weightedTauGradient (i+n)))) -
      spatialDerivative (spatialDerivative (weightedTauGradient (n+1))) := by
  rw [spatialDerivative_virasoroLinear, map_sub, map_add, spatialDerivative_timesSum]
  simp only [spatialDerivative_C_mul, lenardScale_zero, Nat.cast_one,
    inv_one, map_one, zero_add, one_mul]
  ring

/-- All-index linear part of Buryak's spatial Virasoro recursion. -/
theorem virasoroLinear_spatial_recursion (n : ℕ) :
    formalLenardOperator (spatialDerivative (virasoroLinear n)) -
      spatialDerivative (spatialDerivative (virasoroLinear (n+1))) =
      formalEvolutionHom topologicalInitialJet (MvPolynomial.X 1)*weightedTauGradient n +
      4*formalEvolutionHom topologicalInitialJet (MvPolynomial.X 0)*
        spatialDerivative (weightedTauGradient n) +
      (spatialDerivative : TimeSeries → TimeSeries)^[3] (weightedTauGradient n) -
      2*spatialDerivative (weightedTauGradient (n+1)) := by
  rw [spatialDerivative_virasoroLinear, formalLenardOperator_sub,
    formalLenardOperator_add, formalLenardOperator_timesSum,
    spatialDerivative_twice_virasoroLinear]
  simp only [formalLenardOperator_C_mul, weightedTauGradient_lenard,
    lenardScale_zero, Nat.cast_one, inv_one, map_one, zero_add, one_mul,
    Nat.add_assoc]
  rw [formalLenardOperator]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  linear_combination (spatialDerivative (spatialDerivative (spatialDerivative
    (weightedTauGradient n)))) * four_mul_quarter_times

end WP.Analysis.DifferentialPolynomials
