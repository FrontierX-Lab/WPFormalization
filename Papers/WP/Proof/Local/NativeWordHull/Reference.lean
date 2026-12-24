import Papers.WP.Proof.Local.NativeWordHull.FiniteWords
import Papers.WP.Proof.Local.NativeCoreEmbedding.InteriorGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeWordHull
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.NativeCoreEmbedding WP.V5.Local.SupportConjugation
open WP.V5.Local.FilledComponent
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




/-- The exact intrinsic closed-core word-hull locus is expressed on the
SAME ORIGINAL ambient word graph, restricted to the real native interior.
The entire frontier exclusion and both projection directions are proved;
this does not assert a paper support/minimality or outer MI reindexing. -/
theorem reference_word_hull_iff_ambient_interior {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) :
    wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a ↔
      ∃ p ∈ interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
          B.surface.project ⁻¹' wordGraph B.surface a,
        closedGeodesicHull (connectedComponentIn
          (interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
            B.surface.project ⁻¹' wordGraph B.surface a) p)=
          (referenceNativeSurface B hc h W D SP l s hz hs hd).domain := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let hn := reference_native_regularity B hc h W D SP l s hz hs hd
  have hCore : (referenceNativeSurface B hc h W D SP l s hz hs hd).domain=
      CoreCover.coreDomain (sourceDeck (referenceNativeSurface B hc h W D SP l s hz hs hd)) := by
    rw [reference_native_sourceDeck,reference_native_domain]
  have han : ∀ i, a i ∈ sourceDeck (referenceNativeSurface B hc h W D SP l s hz hs hd) := by
    rwa [reference_native_sourceDeck]
  have he := finiteCut_word_hull_iff_interior l.group (source_lift_finite_area B.surface hc l)
    (fullCutSL B hc h W D SP l) hs hd (referencePoint B hc h W D SP s) hz hn hCore a han
  change wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a ↔
    ∃ p ∈ interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
        (referenceNativeSurface B hc h W D SP l s hz hs hd).project ⁻¹'
          wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a,
      closedGeodesicHull (connectedComponentIn
        (interior (referenceNativeSurface B hc h W D SP l s hz hs hd).domain ∩
          (referenceNativeSurface B hc h W D SP l s hz hs hd).project ⁻¹'
            wordGraph (referenceNativeSurface B hc h W D SP l s hz hs hd) a) p)=
          (referenceNativeSurface B hc h W D SP l s hz hs hd).domain at he
  rw [reference_upstairs_wordGraph_interior B hc h W D SP l s hz hs hd a ha] at he
  exact he

end WP.V5.Local.NativeWordHull
