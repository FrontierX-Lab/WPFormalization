import Papers.WP.Proof.Local.NativeCoreDeck.Reference
import Papers.WP.Proof.Geometry.CoherentSL.Source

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


/-- A real point map of the SAME finite native core into the ORIGINAL source,
via the literal cut quotient map and the GIVEN ambient coherent lift. It is
not a decoder; its value on every actual covering point is proved below. -/
def coreToAmbient : (referenceNativeSurface B hc h W D SP l s hz hs hd).Point → B.surface.Point := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  exact fun p => slToSource B.surface hc l
    (FiniteCut.closedPieceAmbientMap l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s) p)

/-- Exact commutation on the REAL core domain; no value outside that domain
is identified with a covering point of the ambient surface. -/
theorem coreToAmbient_project (z : ℍ)
    (hzD : z ∈ (referenceNativeSurface B hc h W D SP l s hz hs hd).domain) :
    coreToAmbient B hc h W D SP l s hz hs hd
      ((referenceNativeSurface B hc h W D SP l s hz hs hd).project z)=B.surface.project z := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  change slToSource B.surface hc l (FiniteCut.closedPieceAmbientMap l.group
    (fullCutSL B hc h W D SP l) (referencePoint B hc h W D SP s)
    ((FiniteCut.finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l)
      (fullCutSL B hc h W D SP l) hs hd (referencePoint B hc h W D SP s) hz).project z))=_
  rw [FiniteCut.finiteCutQuotientSurface_ambient_project l.group
    (source_lift_finite_area B.surface hc l) (fullCutSL B hc h W D SP l) hs hd
    (referencePoint B hc h W D SP s) hz z hzD,slToSource_projection]

end WP.V5.Local.NativeCoreEmbedding
