import Papers.WP.Proof.Spectral.Cusps.EisensteinResidualDefinitions
import Papers.WP.Proof.Spectral.EisensteinCompleteness.AbstractSpan

/-! The span defined by pointwise residues is the finite span of the
actual graph residues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ResidualCompletenessCandidate WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

theorem actualEisensteinResidueSpan_eq_span_range
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (σ : ℝ)
    (v : Fin C.count → ActualOperator.H Γ)
    (h : ∀ j, ∀ᵐ p ∂ActualPDE.surfaceArea Γ,
      Tendsto (fun z : ℂ => (z - (σ : ℂ)) * E j z p) (𝓝[≠] (σ : ℂ)) (𝓝 (v j p))) :
    actualEisensteinResidueSpan Γ C E σ = Submodule.span ℂ (range v) := by
  unfold actualEisensteinResidueSpan
  apply congrArg (Submodule.span ℂ)
  ext u
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, Lp.ext ?_⟩
    filter_upwards [h j, hj] with p hv hu
    exact tendsto_nhds_unique hv hu
  · rintro ⟨j, rfl⟩
    exact ⟨j, h j⟩

end WP.V5.Stage1.EisensteinResidualClassical
