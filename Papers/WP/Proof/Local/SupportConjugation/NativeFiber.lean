import Papers.WP.Proof.Local.SupportConjugation.Relative
import Papers.WP.Proof.Local.NativeCoreDeck.Reference

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck
open WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple WP.V5.Local.CoreSL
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


lemma reference_native_is_core :
    (referenceNativeSurface B hc h W D SP l s hz hs hd).domain=
      CoreCover.coreDomain (sourceDeck (referenceNativeSurface B hc h W D SP l s hz hs hd)) := by
  rw [reference_native_sourceDeck]
  exact reference_native_domain B hc h W D SP l s hz hs hd

/-- Concrete SAME native finite-core / complete-Href graph-hull fiber Haar19.
The deck equality and source/core geometry are all proved outputs of the
actual native construction, never new desired identity fields. The outer
paper carrier reindex and normalized-support comparison remain separate. -/
theorem reference_graph_hull_fiber_unfolding (FH : FixedFrameHaarGeometry)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    let S := referenceNativeSurface B hc h W D SP l s hz hs hd
    let hS := reference_native_regularity B hc h W D SP l s hz hs hd
    let hCore := reference_native_is_core B hc h W D SP l s hz hs hd
    let GammaH := subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)
    (∫⁻ x in frameFundamentalSet (sourceGroup B.surface h),
      ∑' q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s,
        tupleSum GammaH R j (relativeCoreSubset S GammaH j) f ((q.out : PSL2)⁻¹*x) ∂modelFrameHaar)=
      ∫⁻ fr, quotientTupleSum GammaH R j (relativeCoreSubset S GammaH j)
        (relativeCoreSubset_invariant S hS hCore GammaH
          (reference_native_sourceDeck B hc h W D SP l s hz hs hd) j) f fr
        ∂frameMeasure GammaH := by
  dsimp only
  exact graph_hull_tuple_coset_unfolding FH (sourceGroup B.surface h)
    (referenceStabilizer B hc h W D SP s)
    (referenceNativeSurface B hc h W D SP l s hz hs hd)
    (reference_native_regularity B hc h W D SP l s hz hs hd)
    (reference_native_is_core B hc h W D SP l s hz hs hd)
    (reference_native_sourceDeck B hc h W D SP l s hz hs hd) R j f hf

end WP.V5.Local.SupportConjugation
