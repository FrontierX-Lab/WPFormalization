import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LocalTrialTransport
open Set MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {U : Set X} {V : Set Y}

/-- A compactly supported function is transported by a genuine open-set marking
and is zero outside its image. This definition contains no spectral estimate. -/
def transport (h : U ≃ₜ V) (u : U → ℂ) : Y → ℂ :=
  Function.extend Subtype.val (u ∘ h.symm) 0

omit [T2Space X] [T2Space Y] in
theorem transport_on (h : U ≃ₜ V) (u : U → ℂ) (x : V) :
    transport h u x.val = u (h.symm x) := by
  exact congrFun (Function.extend_comp Subtype.val_injective (u ∘ h.symm) 0) x

omit [T2Space X] [T2Space Y] in
theorem transport_off (h : U ≃ₜ V) (u : U → ℂ) {y : Y} (hy : y ∉ V) :
    transport h u y = 0 := by
  apply Function.extend_apply'
  rintro ⟨x, hx⟩
  exact hy (hx ▸ x.property)

omit [T2Space X] in
theorem transport_compact (h : U ≃ₜ V) (u : U → ℂ)
    (hu : HasCompactSupport u) : HasCompactSupport (transport h u) :=
  (hu.comp_isClosedEmbedding h.symm.isClosedEmbedding).extend_zero continuous_subtype_val

omit [T2Space X] in
theorem transport_continuous (hV : IsOpen V) (h : U ≃ₜ V) (u : U → ℂ)
    (hu : Continuous u) (hc : HasCompactSupport u) : Continuous (transport h u) :=
  HasCompactSupport.continuous_extend_zero hV (hu.comp h.symm.continuous)
    (hc.comp_isClosedEmbedding h.symm.isClosedEmbedding)

omit [T2Space X] in
theorem transport_support (h : U ≃ₜ V) (u : U → ℂ)
    (hc : HasCompactSupport u) :
    tsupport (transport h u) ⊆ Subtype.val '' (h '' tsupport u) := by
  have he : tsupport (u ∘ h.symm) = h '' tsupport u := by
    rw [← h.preimage_symm]
    change closure (h.symm ⁻¹' Function.support u) = h.symm ⁻¹' closure (Function.support u)
    exact (h.symm.preimage_closure (Function.support u)).symm
  exact (hc.comp_isClosedEmbedding h.symm.isClosedEmbedding).tsupport_extend_zero_subset
    continuous_subtype_val |>.trans (image_mono he.subset)

omit [T2Space Y] in
/-- Restriction of the original raw function is compactly supported when its
entire closed support lies in the supplied marking domain. -/
theorem restrict_compact (u : X → ℂ) (hu : HasCompactSupport u)
    (hU : tsupport u ⊆ U) : HasCompactSupport (fun x : U => u x.val) := by
  have hi : (Subtype.val : U → X) '' (Subtype.val ⁻¹' tsupport u) = tsupport u := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hU hx⟩,hx,rfl⟩
  have hk : IsCompact ((Subtype.val : U → X) ⁻¹' tsupport u) :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hi.symm ▸ hu)
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  exact subset_tsupport u hx

/-- Actual-area L2 integrability follows from continuity and compact support;
it is not assumed as a new trial-state field. -/
theorem actual_transport_memLp (Γ₀ Γ₁ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ ℍ]
    {U₀ : Set (ActualPDE.Surface Γ₀)} {V₁ : Set (ActualPDE.Surface Γ₁)}
    (hV : IsOpen V₁) (h : U₀ ≃ₜ V₁) (u : U₀ → ℂ)
    (hu : Continuous u) (hc : HasCompactSupport u) :
    MemLp (transport h u) 2 (ActualPDE.surfaceArea Γ₁) :=
  (transport_continuous hV h u hu hc).memLp_of_hasCompactSupport
    (transport_compact h u hc)

end WP.V5.Stage1.LocalTrialTransport
