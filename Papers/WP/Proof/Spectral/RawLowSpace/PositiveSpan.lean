import Papers.WP.Proof.Spectral.ActualLowFamily.Complete
import Papers.WP.Proof.Spectral.ActualConjugation.Spectrum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RawLowSpace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.ActualLowFamily WP.V5.Spectral.ActualConjugation
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The already constructed ALL-mode family spans the ENTIRE actual
positive prefix, rather than an arbitrary subspace of the right size. -/
theorem original_mode_span_eq_window (t:ℝ) :
    Submodule.span ℂ (Set.range (modeVector Γ hG t))=actualWindowSpace Γ hG t := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t):=actualWindowSpace_finite Γ hG t
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (eigenspace_le_actualWindowSpace Γ hG t i.1.val
      (modeEnergy_positive_le Γ hG t i).1 (modeEnergy_positive_le Γ hG t i).2)
      (modeVector_mem Γ hG t i)
  · rw [finrank_span_eq_card (modeVector_orthonormal Γ hG t).linearIndependent]
    exact_mod_cast (modeIndex_card_eq_original_count Γ hG t).trans (actualLowMeasure_window_eq_finrank Γ hG t)

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
/-- The FULL original positive subspace is genuinely conjugation-stable. -/
theorem original_window_conjugate (t:ℝ) (u:ActualPDE.L2Space Γ)
    (hu:u∈actualWindowSpace Γ hG t) : actualConjugate Γ u∈actualWindowSpace Γ hG t := by
  have hmem : actualWindowSpace Γ hG t=
      Submodule.span ℂ (⋃e:{e:ActualOperator.LowEnergy //0<e.val ∧ e.val ≤ t},
        (PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) e.val.val:Set (ActualPDE.L2Space Γ))) := by
    rw [Submodule.span_iUnion]
    simp only [Submodule.span_eq]
    rfl
  rw [hmem] at hu ⊢
  induction hu using Submodule.span_induction with
  | mem u hu=>
    obtain ⟨e,he⟩:=Set.mem_iUnion.mp hu
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨e,
      actual_eigenspace_conjugate Γ hG e.val.val u he⟩)
  | zero=>simpa only [map_zero] using (Submodule.span ℂ _).zero_mem
  | add u v hu hv ihu ihv=>simpa only [map_add] using (Submodule.span ℂ _).add_mem ihu ihv
  | smul c u hu ihu=>
    rw [actualConjugate_complex_smul]
    exact (Submodule.span ℂ _).smul_mem (star c) ihu
end WP.V5.Spectral.RawLowSpace
