import Papers.WP.Proof.Local.PositiveTupleExpansion.Window
import Papers.WP.Proof.Local.NativeCoreDeck.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FixedTuple WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportEquivalence WP.V5.Local.NativeCoreDeck
open WP.V5.Local.CarrierIntegrability WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicUnfold
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- The source I_f on the COMPLETE quotient of the SAME literal native
core group. The native finite domain is used ONLY for full-support testing;
it is not substituted for the complete cover's frame measure. -/
def nativeIFibre (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (Gamma : SurfaceGroup) (hGroup : sourceDeck S=Gamma.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) : ℝ :=
  ∫ fr,signedQuotientTupleSum Gamma R j (relativeCoreSubset S Gamma j)
    (relativeCoreSubset_invariant S h hCore Gamma hGroup j) f fr ∂frameMeasure Gamma

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
    (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
    (hs : let := source_lift_free B.surface l
      ∀ c ∈ fullCutSL B hc h W D SP l,
        InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
          (Ico 0 (Classes.length l.group c)))
    (hd : let := source_lift_free B.surface l
      ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l,c≠d→
        Disjoint (Classes.trace l.group c) (Classes.trace l.group d))

lemma reference_native_core_source :
    (referenceNativeSurface B hc h W D SP l s hz hs hd).domain=
      CoreCover.coreDomain (sourceDeck (referenceNativeSurface B hc h W D SP l s hz hs hd)) := by
  rw [reference_native_sourceDeck]
  exact reference_native_domain B hc h W D SP l s hz hs hd

/-- The old actual physical-support fibre is EXACTLY I_f of the produced
SAME native core, for every arity/radius/test. This is a pointwise geometric
identity; no WP-moduli measure or statistical result is an input. -/
theorem carrierFrameIntegral_eq_nativeIFibre (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    carrierFrameIntegral B hc h SP W D s R j f=
      nativeIFibre (referenceNativeSurface B hc h W D SP l s hz hs hd)
        (reference_native_regularity B hc h W D SP l s hz hs hd)
        (reference_native_core_source B hc h W D SP l s hz hs hd)
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
        (reference_native_sourceDeck B hc h W D SP l s hz hs hd) R j f := by
  unfold carrierFrameIntegral nativeIFibre signedQuotientTupleSum
  congr 1
  funext fr
  have he:=ambientSupportSubset_eq_relativeCoreSubset B hc h W D SP l s hz hs hd j
  congr 1
  · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ he]
  · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ he]

end WP.V5.Stage1.CyclicModels
