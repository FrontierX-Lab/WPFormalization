import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellDictionary

/-! BC (22) for the SAME native formal weighted tree series. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set
open scoped ENNReal

lemma actual_treeSeries_dictionary (x θ:ℝ) :
    treeSeries x θ=weightedActualCells (ENNReal.ofReal x) θ := by
  classical
  unfold treeSeries treeCoefficient weightedActualCells
  simp_rw [actual_cellMeasure_dictionary,←ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro s
  simp only [mul_ite,mul_zero]
  rw [tsum_eq_single s.numLeaves]
  · simp only [↓reduceIte]
  · intro N hN
    exact ite_eq_right (Ne.symm hN)

lemma actual_treeSeries_integral_equation (x θ:ℝ) (hθ:θ∈Ico 0 Real.pi) :
    treeSeries x θ=ENNReal.ofReal x+
      ∫⁻ p:ℝ×ℝ, if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
        treeSeries x p.1*treeSeries x p.2 else 0 := by
  rw [actual_treeSeries_dictionary,weightedActualCells_equation _ θ hθ]
  simp_rw [←actual_treeSeries_dictionary]

end WP.V5.Brownian.BC.CoefficientRoot
