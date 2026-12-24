import Papers.WP.Proof.Intersection.KdV.VirasoroKdV.SpatialRecursion
import Papers.WP.Proof.Intersection.KdV.TimeSumsExchange

noncomputable section
open scoped BigOperators
namespace WP.Analysis.DifferentialPolynomials

/-- The zeroth term and the shifted tail of an arbitrary infinite time sum. -/
theorem timesSum_head_tail (f : ℕ → TimeSeries) :
    timesSum f = MvPowerSeries.X 0 * f 0 + shiftedTimes (fun i => f (i+1)) := by
  have hhead (a : TimeSeries) : timesSum (fun i => if i = 0 then a else 0) =
      MvPowerSeries.X 0 * a := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_timesSum_as_products]
    apply Finset.sum_eq_single 0
    · intro i hi hi0
      simp [hi0]
    · intro h0
      simpa using coeff_X_mul_of_not_support a d 0 h0
  rw [← timesSum_shiftedEntry, ← hhead, ← timesSum_add]
  apply congrArg timesSum
  funext i
  cases i <;> simp [shiftedEntry]

/-- There are no spatial boundary terms for sums weighted by t_(i+1). -/
theorem formalLenardOperator_shiftedTimes (f : ℕ → TimeSeries) :
    formalLenardOperator (shiftedTimes f) = shiftedTimes (fun i => formalLenardOperator (f i)) := by
  have hzero : formalLenardOperator 0 = 0 := by
    simp [formalLenardOperator, Function.iterate_succ_apply']
  change formalLenardOperator (timesSum (shiftedEntry f)) =
    timesSum (shiftedEntry (fun i => formalLenardOperator (f i)))
  rw [formalLenardOperator_timesSum]
  simp only [shiftedEntry, ↓reduceIte, mul_zero, map_zero, add_zero]
  apply congrArg timesSum
  funext i
  cases i <;> simp [hzero, shiftedEntry]

/-- Exact cancellation of the existing double-factorial gradient normalization. -/
theorem inverse_scale_spatial_gradient (i : ℕ) :
    MvPowerSeries.C ((lenardScale (i+1) : ℚ)⁻¹) *
      spatialDerivative (weightedTauGradient i) = formalTauHessian 0 i := by
  have hn : (lenardScale (i+1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (lenardScale_pos (i+1))
  rw [weightedTauGradient, Derivation.map_smul, pderiv_tauGradient,
    MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hn, map_one, one_mul]

theorem spatial_gradient_zero_string :
    spatialDerivative (weightedTauGradient 0) =
      shiftedTimes (fun i => MvPowerSeries.C ((lenardScale (i+1) : ℚ)⁻¹) *
        spatialDerivative (weightedTauGradient i)) + MvPowerSeries.X 0 := by
  have h := tauGradient_string 0
  have h0 : spatialDerivative (weightedTauGradient 0) = formalTauHessian 0 0 := by
    simpa [lenardScale] using inverse_scale_spatial_gradient 0
  rw [h0]
  simp only [inverse_scale_spatial_gradient]
  simpa [shiftedEntry, formalTauHessian_symm] using h

theorem formalLenardOperator_spatial_variable :
    formalLenardOperator (MvPowerSeries.X 0) =
      2 * spatialDerivative (weightedTauGradient 0) +
        MvPowerSeries.X 0 * spatialDerivative (spatialDerivative (weightedTauGradient 0)) := by
  rw [spatialDerivative_twice_weightedTauGradient_zero,
    spatialDerivative_weightedTauGradient, resolventCoefficient_one]
  simp only [formalLenardOperator, Function.iterate_succ_apply', Function.iterate_zero_apply,
    spatialDerivative, MvPowerSeries.pderiv_X_self, Derivation.map_one_eq_zero, map_zero,
    mul_one, mul_zero, add_zero]
  ring

/-- The initial linear Virasoro residual has vanishing second spatial derivative. -/
theorem virasoroLinear_zero_spatial_twice :
    spatialDerivative (spatialDerivative (virasoroLinear 0)) = 0 := by
  have h := congrArg formalLenardOperator spatial_gradient_zero_string
  rw [weightedTauGradient_lenard, formalLenardOperator_add,
    formalLenardOperator_shiftedTimes, formalLenardOperator_spatial_variable] at h
  simp only [formalLenardOperator_C_mul, weightedTauGradient_lenard, zero_add] at h
  have hs := timesSum_head_tail (fun i => MvPowerSeries.C ((lenardScale i : ℚ)⁻¹) *
    spatialDerivative (spatialDerivative (weightedTauGradient i)))
  simp only [lenardScale_zero, Nat.cast_one, inv_one, map_one, one_mul] at hs
  rw [spatialDerivative_twice_virasoroLinear]
  simp only [Nat.add_zero, zero_add]
  linear_combination hs - h

end WP.Analysis.DifferentialPolynomials
