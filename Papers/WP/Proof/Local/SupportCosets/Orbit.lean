import Papers.WP.Proof.Local.SupportCosets.Downstairs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.SupportCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.FilledComponent WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

theorem componentStabilizer_move (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
    (g : Deck Gamma) (c : Vertex Gamma cut) :
    componentStabilizer Gamma cut (componentAction Gamma cut g c) =
      (componentStabilizer Gamma cut c).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g c

theorem componentStabilizer_eq_regionStabilizer (Gamma : SurfaceGroup) {m : ℕ}
    (cut : Fin m → PSLAxis Gamma) (c : Vertex Gamma cut) :
    componentStabilizer Gamma cut c = MulAction.stabilizer (Deck Gamma) (componentRegion Gamma cut c) := by
  ext g
  rw [mem_componentStabilizer_iff_region]
  rfl

/-- Equality of actual translates gives equality of actual stabilizer cosets. -/
theorem set_orbit_cosets_eq_of_smul_eq (Gamma : SurfaceGroup) (S : Set ℍ) (g k : Deck Gamma)
    (he : g • S = k • S) :
    (QuotientGroup.mk g : Deck Gamma ⧸ MulAction.stabilizer (Deck Gamma) S) = QuotientGroup.mk k := by
  apply (MulAction.orbitEquivQuotientStabilizer (Deck Gamma) S).symm.injective
  apply Subtype.ext
  simpa only [MulAction.orbitEquivQuotientStabilizer_symm_apply] using he

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

/-- The cut representation is proved equal to the independently defined
physical reference lift, with a visible cut-membership proof parameter. -/
theorem reference_region_eq_filled_component (s : SupportCluster B hc h W D)
    (hCut : referencePoint B hc h W D P s ∈ cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) :
    componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P)
      (cutReferenceVertex B hc h W D P s hCut) = referenceLift B hc h W D P s := by
  have hr := referencePoint_in_region B hc h W D P s hCut
  have hu := referencePoint_mem B hc h W D P s
  apply Subset.antisymm
  · exact (componentRegion_preconnected _ _ _).subset_connectedComponentIn hr
      (component_meeting_support_subset B hc h W D P _ s ⟨_,hr,hu⟩)
  · have hsub := connectedComponentIn_mono (referencePoint B hc h W D P s)
      (liftedInterior_subset_cutOpen B hc h W D P s)
    rw [← FilledComponent.componentRegion_eq_componentIn _ _ _ ⟨_,hr.1⟩ hr.2] at hsub
    exact hsub

theorem referenceStabilizer_eq_cut (s : SupportCluster B hc h W D)
    (hCut : referencePoint B hc h W D P s ∈ cutOpen (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) :
    referenceStabilizer B hc h W D P s =
      componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P)
        (cutReferenceVertex B hc h W D P s hCut) := by
  rw [componentStabilizer_eq_regionStabilizer,reference_region_eq_filled_component]
  rfl

theorem support_component_is_reference_translate
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (hmeet : (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ∩
      liftedInterior B hc h W D P s).Nonempty) :
    ∃ g : Deck (sourceGroup B.surface h),
      g • referenceLift B hc h W D P s = componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c := by
  have hCut := liftedInterior_subset_cutOpen B hc h W D P s (referencePoint_mem B hc h W D P s)
  let c0 := cutReferenceVertex B hc h W D P s hCut
  have hDown := downstairs_components_eq_of_support_meet B hc h W D P QH s c0 c
    ⟨referencePoint B hc h W D P s,referencePoint_in_region B hc h W D P s hCut,
      referencePoint_mem B hc h W D P s⟩ hmeet
  obtain ⟨g,hg⟩ := (CutTree.Classical.downstairs_component_orbit _ _
    (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P) c0 c).mp hDown
  refine ⟨g,?_⟩
  rw [← hg,componentRegion_move]
  rw [reference_region_eq_filled_component]
  rfl

theorem support_component_stabilizer_conjugate
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (hmeet : (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c ∩
      liftedInterior B hc h W D P s).Nonempty) :
    ∃ g : Deck (sourceGroup B.surface h),
      componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
        (referenceStabilizer B hc h W D P s).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g,hg⟩ := support_component_is_reference_translate B hc h W D P QH s c hmeet
  refine ⟨g,?_⟩
  rw [componentStabilizer_eq_regionStabilizer,← hg]
  exact MulAction.stabilizer_smul_eq_stabilizer_map_conj g _

end WP.V5.Local.SupportCosets
