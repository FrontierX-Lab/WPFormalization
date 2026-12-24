import Papers.WP.Proof.Local.NativeCoreEmbedding.PointMap
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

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



/-- The real native-core map is injective on its physical INTERIOR. Its
possibly coincident boundary germs are not silently identified in the source. -/
theorem coreToAmbient_interior_injective :
    InjOn (coreToAmbient B hc h W D SP l s hz hs hd)
      ((referenceNativeSurface B hc h W D SP l s hz hs hd).project ''
        interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  intro p hp q hq he
  apply FiniteCut.IntrinsicBoundary.ambient_interior_injective l.group
    (fullCutSL B hc h W D SP l) (referencePoint B hc h W D SP s) hz
    (source_lift_finite_area B.surface hc l) hs hd hp hq
  exact (slToSource_bijective B.surface hc l).1 he

end WP.V5.Local.NativeCoreEmbedding
