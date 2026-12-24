import Papers.WP.Proof.Spectral.ActualCuspExclusion.CompactDefect
import Papers.WP.Proof.Spectral.OperatorFormCore.CompactDefectSpectrum
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges

/-! The lower exclusion for the essential spectrum of the actual operator. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.V5.Spectral.OperatorFormCore

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The exact actual graph has no essential spectral point below the
sharp cusp threshold. -/
theorem actual_essentialRealSpectrum_subset_quarter_ray
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    essentialRealSpectrum (laplacian Γ hC) ⊆ Ici (1 / 4 : ℝ) := by
  obtain ⟨K, hK, hEnergy⟩ := exists_actual_quotient_quarter_compact_defect Γ
  let A := laplacian Γ hC
  refine essentialRealSpectrum_subset_of_compact_defect A (laplacian_selfAdjoint Γ hC)
    (laplacian_isClosed Γ hC) (quotientL2Restrict Γ K) (1 / 4) (5 / 4) ?_ ?_
  · intro p hp
    have hGraph := laplacian_graph Γ hC
    have hp' : p ∈ closedDifferentialGraph Γ :=
      Eq.mp (congrArg (fun G : Submodule ℂ (H Γ × H Γ) => p ∈ G) hGraph) hp
    exact hEnergy p hp'
  · intro M hM
    have hGraph := laplacian_graph Γ hC
    have hTB := totallyBounded_quotient_restricted_closedGraph Γ K hK M hM
    exact Eq.mpr (congrArg (fun G : Submodule ℂ (H Γ × H Γ) =>
      TotallyBounded ((fun p : H Γ × H Γ => quotientL2Restrict Γ K p.1) ''
        {p | p ∈ G ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M})) hGraph) hTB

end WP.V5.Task2.CriticalMoving.ActualOperator
