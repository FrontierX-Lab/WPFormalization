import Papers.WP.Proof.Local.NativeCoreEmbedding.Trace
import Papers.WP.Proof.Local.SupportConjugation.NativeFiber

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
open WP.V5.Local.SupportConjugation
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



/-- The whole real intrinsic hyperbolic trace maps to the SAME original
ambient trace, using the actual inherited group and actual native domain. -/
theorem reference_wordTrace_image (w : PSL2)
    (hw : w ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (hax : IsAxial w) :
    coreToAmbient B hc h W D SP l s hz hs hd ''
      closedWordTrace (referenceNativeSurface B hc h W D SP l s hz hs hd) w=
        closedWordTrace B.surface w := by
  apply trace_image_of_projection_commutes _ B.surface
    (coreToAmbient B hc h W D SP l s hz hs hd)
    (coreToAmbient_project B hc h W D SP l s hz hs hd)
    (reference_native_is_core B hc h W D SP l s hz hs hd) w _ hax
  rwa [reference_native_sourceDeck]

/-- The ENTIRE actual intrinsic word graph has the exact original ambient
image. This is a proved same-object bridge, not a full-support comparison
field or an inferred consequence of length equality. -/
theorem reference_wordGraph_image {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) :
    coreToAmbient B hc h W D SP l s hz hs hd ''
      wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a=wordGraph B.surface a := by
  apply wordGraph_image_of_projection_commutes _ B.surface
    (coreToAmbient B hc h W D SP l s hz hs hd)
    (coreToAmbient_project B hc h W D SP l s hz hs hd)
    (reference_native_is_core B hc h W D SP l s hz hs hd) a
  intro i
  rw [reference_native_sourceDeck]
  exact ha i

end WP.V5.Local.NativeCoreEmbedding
