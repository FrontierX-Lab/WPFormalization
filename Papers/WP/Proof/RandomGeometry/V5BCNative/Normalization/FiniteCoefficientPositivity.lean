import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellDictionary

/-! True positivity/finiteness for the SAME native actual coefficient. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open Set MeasureTheory
open scoped ENNReal

lemma actual_coefficient_finite_positive (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (N:ℕ) (hN:0 < N) :
    0 < treeCoefficient N θ ∧ treeCoefficient N θ < ∞ := by
  rw [←CoefficientRoot.actual_treeCoefficient_dictionary]
  exact ⟨WP.V5.BC.treeCoefficient_pos θ N hθ hN,WP.V5.BC.treeCoefficient_lt_top θ N⟩

end WP.V5.Brownian.BC.CriticalNormalization
