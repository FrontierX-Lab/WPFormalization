import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EndpointFiniteArea
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Support

/-! Keep the full original subquarter spectrum and the simple constant
mode at the literal zero-waist endpoint. -/

noncomputable section
namespace WP.V5.Spectral.SchulzeExact
open Set MeasureTheory WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.OriginalRayleigh
open scoped NNReal MatrixGroups UpperHalfPlane ENNReal

private theorem endpoint_finiteMeasure (F : NormalSourceFamily) :
    let := F.discrete 0
    let := F.free 0
    IsFiniteMeasure (ActualPDE.surfaceArea (sourceGroup 0)) := by
  dsimp only
  let : DiscreteTopology (sourceGroup 0) := F.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := F.free 0
  constructor
  exact lt_top_iff_ne_top.mpr zero_waist_source_area_ne_top

/-- Finiteness of the actual small eigenvalue set and all its complex
eigenspaces at the zero-waist source. The constant mode is included. -/
theorem zero_waist_actual_small_spectrum_finite (F : NormalSourceFamily) :
    let := F.discrete 0
    let := F.free 0
    let A := ActualOperator.laplacian (sourceGroup 0) (F.graph 0)
    Set.Finite {t : ℝ | PartialSpectral.IsEigenvalue A t ∧ t < 1 / 4} ∧
      ∀ t : ℝ, PartialSpectral.IsEigenvalue A t → t < 1 / 4 →
        FiniteDimensional ℂ (PartialSpectral.eigenspace A t) := by
  dsimp only
  let : DiscreteTopology (sourceGroup 0) := F.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := F.free 0
  let : IsFiniteMeasure (ActualPDE.surfaceArea (sourceGroup 0)) := endpoint_finiteMeasure F
  let Γ := sourceGroup 0
  let A := ActualOperator.laplacian Γ (F.graph 0)
  have hF := ActualOperator.finite_area_subquarter_finite Γ (F.graph 0)
  refine ⟨(hF.insert 0).subset ?_,fun t _ _ => ActualOperator.finite_area_eigenspaces Γ (F.graph 0) t⟩
  intro t ht
  rcases lt_trichotomy t 0 with h | h | h
  · exact (ht.1 (WP.V5.Stage1.RegularizedHeat.SignedIntegrals.negative_eigenspace_eq_bot A
      (ActualOperator.actual_laplacian_nonnegative Γ (F.graph 0)) t h)).elim
  · exact Or.inl h
  · exact Or.inr ⟨h,ht.2,ht.1⟩

/-- The small spectral product at the original endpoint contains the
genuine constant mode exactly once. -/
theorem zero_waist_actual_constant_mode_finrank (F : NormalSourceFamily) :
    let := F.discrete 0
    let := F.free 0
    Module.finrank ℂ
      (PartialSpectral.eigenspace (ActualOperator.laplacian (sourceGroup 0) (F.graph 0)) 0) = 1 := by
  dsimp only
  let : DiscreteTopology (sourceGroup 0) := F.discrete 0
  let : IsCancelSMul (sourceGroup 0) ℍ := F.free 0
  let : IsFiniteMeasure (ActualPDE.surfaceArea (sourceGroup 0)) := endpoint_finiteMeasure F
  rw [ActualOperator.zero_eigenspace_eq_constants (sourceGroup 0) (F.graph 0)]
  change Module.finrank ℂ (Submodule.span ℂ {ActualOperator.oneL2 (sourceGroup 0)}) = 1
  exact finrank_span_singleton (source_oneL2_ne_zero (sourceGroup 0))

end WP.V5.Spectral.SchulzeExact
