import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorReference

/-! Below the essential threshold the quantitative zero-indexed level
bound yields the literal number of positive eigenvalues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.PlanarCutoffs

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral WP.V5.DenseSpectral

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph Δ))

theorem original_positive_count_of_variational_level_lt
    [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (j : ℕ) (t : ℝ) (ht : 0 < t) (ht4 : t < 1/4)
    (hLevel : originalClosedVariationalLevel Δ hG j < ENNReal.ofReal t) :
    (j : ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Δ hG) (Ioc 0 t) := by
  unfold originalClosedVariationalLevel at hLevel
  obtain ⟨V,hV⟩ := iInf_lt_iff.mp hLevel
  obtain ⟨hd,hd'⟩ := iInf_lt_iff.mp hV
  obtain ⟨hRank,hBound⟩ := iInf_lt_iff.mp hd'
  apply original_positive_count_of_variational_subspace Δ hG hnc j t ht ht4 V hd hRank
  intro f hf
  by_cases h0 : f = 0
  · rw [h0, ActualDualEnergy.energy_zero_of_nonnegative Δ hG (laplacian_nonnegative Δ hG)]
    simp
  · let u : V := ⟨f,hf⟩
    have hdiv : ActualDualEnergy.energy Δ hG f / ENNReal.ofReal (‖f‖^2) ≤ ENNReal.ofReal t := by
      refine le_trans ?_ hBound.le
      exact le_iSup_of_le u (le_iSup (fun (_ : (u : ActualPDE.L2Space Δ) ≠ 0) =>
        ActualDualEnergy.energy Δ hG _ / ENNReal.ofReal (‖(u : ActualPDE.L2Space Δ)‖^2)) h0)
    have hden : ENNReal.ofReal (‖f‖^2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr h0) 2)).ne'
    have h := (ENNReal.div_le_iff_le_mul (Or.inl hden) (Or.inl ENNReal.ofReal_ne_top)).mp hdiv
    rwa [← ENNReal.ofReal_mul ht.le] at h

end WP.V5.Spectral.PlanarCutoffs
