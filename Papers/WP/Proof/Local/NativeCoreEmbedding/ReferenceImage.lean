import Papers.WP.Proof.Local.NativeCoreEmbedding.Interior
import Papers.WP.Proof.Local.SupportConjugation.CoreGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.NativeCoreEmbedding
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.CutTree
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL
open WP.V5.Local.FilledComponent WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Stage1.NativeQuotient

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)

/-- The independently fixed physical reference lift projects onto the WHOLE
same support. The ordinary actual cut-cover orbit dictionary, not individual
closed-geodesic conjugacies, supplies the common reference translate. -/
theorem referenceLift_project_image
    (QH : QuotientGeometrySpecification (sourceGroup B.surface h)) (s : SupportCluster B hc h W D) :
    B.surface.project '' referenceLift B hc h W D SP s=filledInterior B hc h W D SP s := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact connectedComponentIn_subset (liftedInterior B hc h W D SP s)
      (referencePoint B hc h W D SP s) hz
  · intro p hp
    obtain ⟨z,_hzD,hzP⟩ := B.surface.surjective_on_domain p
    have hzU : z ∈ liftedInterior B hc h W D SP s := by
      change B.surface.project z ∈ filledInterior B hc h W D SP s
      rwa [hzP]
    have hzC := liftedInterior_subset_cutOpen B hc h W D SP s hzU
    let c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) := ConnectedComponents.mk ⟨z,hzC⟩
    have hzR : z ∈ componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D SP) c := ⟨hzC,rfl⟩
    obtain ⟨g,hg⟩ := support_component_is_reference_translate B hc h W D SP QH s c ⟨z,hzR,hzU⟩
    have hzg : z ∈ g • referenceLift B hc h W D SP s := hg.symm ▸ hzR
    obtain ⟨w,hw,he⟩ := hzg
    refine ⟨w,hw,?_⟩
    calc
      B.surface.project w=B.surface.project ((g : PSL2) • w) :=
        (source_project_deck B.surface h g w (hc ▸ mem_univ w)).symm
      _=B.surface.project z := congrArg B.surface.project he
      _=p := hzP

variable (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
  (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
  (hs : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
  (hd : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d))

/-- The ACTUAL native core interior image equals the original filled
support, with no native-support identity premise and no orientation inference
from an arbitrary intrinsic metric map. -/
theorem coreToAmbient_image_interior :
    coreToAmbient B hc h W D SP l s hz hs hd ''
      ((referenceNativeSurface B hc h W D SP l s hz hs hd).project ''
        interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain)=
      filledInterior B hc h W D SP s := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  have he : coreToAmbient B hc h W D SP l s hz hs hd ''
      ((referenceNativeSurface B hc h W D SP l s hz hs hd).project ''
        interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain)=
      B.surface.project '' interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain := by
    rw [Set.image_image]
    apply Set.image_congr
    intro z hzD
    exact coreToAmbient_project B hc h W D SP l s hz hs hd z (interior_subset hzD)
  rw [he]
  change B.surface.project '' interior (FiniteCut.pieceDomain l.group
    (fullCutSL B hc h W D SP l) (referencePoint B hc h W D SP s))=_
  rw [FiniteCut.pieceDomain_interior_eq_component l.group (fullCutSL B hc h W D SP l)
    (referencePoint B hc h W D SP s) hz,reference_component_eq B hc h W D SP l s]
  exact referenceLift_project_image B hc h W D SP
    (quotientGeometrySpecification_of_lift (sourceGroup B.surface h) l) s

end WP.V5.Local.NativeCoreEmbedding
