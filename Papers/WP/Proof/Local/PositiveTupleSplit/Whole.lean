import Papers.WP.Proof.Local.PositiveTupleSplit.Signed
import Papers.WP.Proof.Local.PositiveTupleSplit.Vanishing
import Papers.WP.Proof.Local.FrameHaar.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition WP.V5.Local.CarrierIntegrability
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.TupleIntegral WP.V5.Local.SupportCosets WP.V5.Local.SupportEquivalence
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportEvent WP.V5.Local.CosetUnfolding
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Literal signed integral in the complete cover of the SAME actual
reference stabilizer. Its full physical-support event and both primitive
orientations are unchanged. Infinite coarea is allowed. -/
def carrierFrameIntegral (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ) : ℝ :=
  ∫ fr, signedQuotientTupleSum
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) R j
    (ambientSupportSubset B hc h W D SP s j)
    (local_support_conjugation_invariant B hc h W D SP s j) f fr
      ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))

/-- Positive-order deterministic signed three-support expansion, with the
nonannular term already unfolded over ACTUAL carriers and complete covers.
The elementary terms still use their actual source-frame predicates here;
identifying them with the normalized universal U-fibres is a separate step. -/
theorem exists_positive_three_support_spatial_formula (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (D : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (D Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (D Y) SP (s Y)) ∧
      ∀ (R : ℝ), 0≤R → ∀ (j : ℕ), 0<j → ∀ (f : (Fin j → PSL2) → ℝ), Measurable f →
      ∀ C : ℝ, (∀ a, |f a|≤C) →
      Summable (fun Y => carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j f) ∧
      (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j univ
        (univTupleSubset_invariant _ j) f fr ∂frameMeasure (sourceGroup B.surface h)) =
      (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
        (parabolicTupleSubset_invariant B h j) f fr ∂frameMeasure (sourceGroup B.surface h))+
      (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
        (simpleCyclicTupleSubset_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h))+
      ∑' Y, carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j f := by
  obtain ⟨W,D,s,hY,hFormula⟩ := exists_signed_physical_carrier_unfolding B hc h SP l FrameHaar.fixedFrameHaarGeometry
  refine ⟨W,D,s,hY,?_⟩
  intro R hR j hj f hf C hC
  obtain ⟨hSum,hEq⟩ := hFormula R hR j f hf C hC
  refine ⟨hSum,?_⟩
  rw [signed_frame_three_support_partition B hc h SP l R hR j hj f hf C hC,hEq]
  rfl

end WP.V5.Stage1.PositiveTupleSplit
