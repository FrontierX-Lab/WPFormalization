import Papers.WP.Proof.Local.NativeCoreEmbedding.ReferenceImage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeCoreEmbedding
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCut
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
  (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
  (hs : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
  (hd : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d))



/-- Exact preimage of the original open support is the REAL native interior.
Boundary germs cannot acquire interior points by the ambient identification. -/
theorem coreToAmbient_preimage_support :
    (coreToAmbient B hc h W D SP l s hz hs hd) ⁻¹' filledInterior B hc h W D SP s=
      (referenceNativeSurface B hc h W D SP l s hz hs hd).project ''
        interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  ext p
  constructor
  · intro hp
    obtain ⟨z,hzD,hzP⟩ := (referenceNativeSurface B hc h W D SP l s hz hs hd).surjective_on_domain p
    have hzY : z ∈ liftedInterior B hc h W D SP s := by
      change B.surface.project z ∈ filledInterior B hc h W D SP s
      rw [←coreToAmbient_project B hc h W D SP l s hz hs hd z hzD,hzP]
      exact hp
    have hzC := liftedInterior_subset_cutOpen B hc h W D SP s hzY
    have hzSL : z ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l) := by rwa [fullCutOpen_eq]
    have hzU : z ∈ FiniteCut.cutComponent l.group (fullCutSL B hc h W D SP l)
        (referencePoint B hc h W D SP s) :=
      (FiniteCut.pieceDomain_inter_cutOpen l.group (fullCutSL B hc h W D SP l)
        (referencePoint B hc h W D SP s) hz).subset ⟨hzD,hzSL⟩
    refine ⟨z,?_,hzP⟩
    change z ∈ interior (FiniteCut.pieceDomain l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s))
    rwa [FiniteCut.pieceDomain_interior_eq_component l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s) hz]
  · intro hp
    have hm := Set.mem_image_of_mem (coreToAmbient B hc h W D SP l s hz hs hd) hp
    rwa [coreToAmbient_image_interior] at hm

end WP.V5.Local.NativeCoreEmbedding
