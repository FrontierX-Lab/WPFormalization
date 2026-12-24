import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualCriticalRadius
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSeriesIdentification

/-! Minimal complete analytic dictionary for appS38--46 on the unique actual
finite angle cells. No infinite-tree law or abstract named-law field is added. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open WP WP.Analysis CoefficientRoot Set Filter MeasureTheory
open scoped Topology ENNReal

lemma actual_treeSeries_subcritical (θ:ℝ) (hθ:θ∈Ico 0 Real.pi)
    (x:ℝ) (hx:x∈Ico 0 xiCrit) :
    treeSeries x θ=ENNReal.ofReal (actualCellGerm θ (x:ℂ)).re := by
  have hs:=actualCellGerm_real_hasSum_critical_disk θ hθ x
    (by rw [abs_of_nonneg hx.1];exact hx.2)
  simp only [pow_zero,one_mul] at hs
  rw [←hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun N=>mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hx.1 N)) hs.summable]
  unfold treeSeries
  apply tsum_congr
  intro N
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_pow hx.1,
    ENNReal.ofReal_toReal (actual_treeCoefficient_finite N θ),mul_comm]

 theorem actual_bp_tree_series_definition (θ:ℝ) (hθ:θ∈Ico 0 Real.pi) :
    (∀ N:ℕ,WP.coeff (actualCellGerm θ) N=((treeCoefficient N θ).toReal:ℂ)) ∧
    (cellPowerSeries θ).radius=ENNReal.ofReal xiCrit ∧
    (∀ x∈Ico 0 xiCrit,treeSeries x θ=ENNReal.ofReal (actualCellGerm θ (x:ℂ)).re) ∧
    treeSeries xiCrit θ=ENNReal.ofReal (Fcrit θ) ∧
    H θ=J0 (WP.firstJ₀Zero*θ/Real.pi) := by
  exact ⟨actualCellGerm_coeff θ,actual_critical_cell_radius_eq θ hθ,
    fun x hx=>actual_treeSeries_subcritical θ hθ x hx,
    actual_critical_series_identification θ hθ,rfl⟩

end WP.V5.Brownian.BC.CriticalNormalization
