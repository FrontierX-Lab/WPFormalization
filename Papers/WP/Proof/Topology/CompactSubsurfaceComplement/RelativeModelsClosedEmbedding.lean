import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior

/-! The three literal relative models descend through the actual closed
embedding of the convex quotient in the full orbit surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {e : X → Y}

private def closure_image_homeomorph (he : IsClosedEmbedding e) (V : Set X) :
    closure V ≃ₜ closure (e '' V) :=
  (he.isEmbedding.homeomorphImage (closure V)).trans (Homeomorph.setCongr (he.closure_image_eq V).symm)

private theorem closure_image_homeomorph_val (he : IsClosedEmbedding e) (V : Set X) (p : closure V) :
    (closure_image_homeomorph he V p).val = e p.val := rfl

private theorem image_closure_model (he : IsClosedEmbedding e) (V : Set X)
    {Z : Type} [TopologicalSpace Z] (m : Z ≃ₜ closure (e '' V)) :
    e ∘ (fun z => ((m.trans (closure_image_homeomorph he V).symm) z).val) = fun z => (m z).val := by
  funext z
  exact (closure_image_homeomorph_val he V ((closure_image_homeomorph he V).symm (m z))).symm.trans
    (congrArg Subtype.val ((closure_image_homeomorph he V).apply_symm_apply (m z)))

/-- The exact compact disk model restricts through an original closed
embedding without changing either the region or its attachment. -/
theorem relativeDisk_of_closedEmbedding_image (he : IsClosedEmbedding e) (V A : Set X)
    (h : RelativeDisk (e '' V) (e '' A)) : RelativeDisk V A := by
  obtain ⟨F,hF,hA⟩ := h
  let E := F.trans (closure_image_homeomorph he V).symm
  have hEF := image_closure_model he V F
  refine ⟨E,?_,?_⟩
  · apply he.injective.image_injective
    rw [←image_comp,hEF]
    exact hF
  · apply he.injective.image_injective
    rw [←image_comp,hEF]
    exact hA

/-- The exact relative physical annulus restricts through a closed
embedding while keeping its whole physical endpoint. -/
theorem relativeBoundaryAnnulus_of_closedEmbedding_image (he : IsClosedEmbedding e)
    (V A B : Set X) (h : RelativeBoundaryAnnulus (e '' V) (e '' A) (e '' B)) :
    RelativeBoundaryAnnulus V A B := by
  obtain ⟨F,hF,hA,hB⟩ := h
  let E := F.trans (closure_image_homeomorph he V).symm
  have hEF := image_closure_model he V F
  have h₀ (s : LoopCircle) : e (E (s,0)).val = (F (s,0)).val := congrFun hEF (s,0)
  have h₁ (s : LoopCircle) : e (E (s,1)).val = (F (s,1)).val := congrFun hEF (s,1)
  refine ⟨E,?_,?_,?_⟩
  · apply he.injective.image_injective
    rw [←image_comp,hEF]
    exact hF
  · apply he.injective.image_injective
    rw [←range_comp]
    exact (congrArg range (funext h₀)).trans hA
  · apply he.injective.image_injective
    rw [←range_comp]
    exact (congrArg range (funext h₁)).trans hB

/-- The exact relative cusp restricts through a closed embedding while
keeping the original complete noncompact closure. -/
theorem relativeCusp_of_closedEmbedding_image (he : IsClosedEmbedding e) (V A : Set X)
    (h : RelativeCusp (e '' V) (e '' A)) : RelativeCusp V A := by
  obtain ⟨F,hF,hA⟩ := h
  let E := F.trans (closure_image_homeomorph he V).symm
  have hEF := image_closure_model he V F
  have h₀ (s : LoopCircle) : e (E (s,⟨0,by simp⟩)).val = (F (s,⟨0,by simp⟩)).val :=
    congrFun hEF (s,⟨0,by simp⟩)
  refine ⟨E,?_,?_⟩
  · apply he.injective.image_injective
    rw [←image_comp,hEF]
    exact hF
  · apply he.injective.image_injective
    rw [←range_comp]
    exact (congrArg range (funext h₀)).trans hA

end WP.V5.Stage1.SupportRelativeCandidate
