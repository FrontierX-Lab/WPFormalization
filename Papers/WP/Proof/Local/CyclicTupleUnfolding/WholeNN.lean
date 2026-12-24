import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicSum
import Papers.WP.Proof.Local.PositiveTupleSplit.Partition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.CarrierPartition
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportConjugation
open WP.V5.Local.SupportEvent WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets WP.V5.Local.SupportEquivalence
open WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Literal complete-cover nonnegative full-support fibre. The restriction
is the SAME proved physical-support event, not all intrinsic tuples. -/
def carrierNNFrameIntegral (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ fr, quotientTupleSum
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) R j
    (ambientSupportSubset B hc h W D SP s j)
    (local_support_conjugation_invariant B hc h W D SP s j) f fr
      ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))

/-- The actual positive-order three-support orbital expansion, indexed by
SAME-source cusp labels, ORIGINAL unoriented simple curves, and actual carrier
images. All fibres are actual complete subgroup covers; universal elementary
model normalization and WP-moduli integration are separate statements. -/
theorem exists_positive_three_support_cyclic_cover_expansion (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (D : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (D Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (D Y) SP (s Y)) ∧
      ∀ (R : ℝ) (j : ℕ), 0<j → ∀ (f : (Fin j → PSL2) → ℝ≥0∞), Measurable f →
      (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j univ
        (univTupleSubset_invariant _ j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      (∑' i : Fin n, ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (Subgroup.zpowers (P.generator i))) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure
          (subgroupSurface (sourceGroup B.surface h) (Subgroup.zpowers (P.generator i))))+
      (∑' gamma : SimpleCurve B, ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h)
          (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure
          (subgroupSurface (sourceGroup B.surface h)
            (Subgroup.zpowers (sourceCurveAxis B.surface B.curves h gamma.val).deck)))+
      ∑' Y, carrierNNFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j f := by
  obtain ⟨W,D,s,hY,hFormula⟩ := exists_whole_physical_carrier_unfolding B hc h SP l
    WP.V5.Local.FrameHaar.fixedFrameHaarGeometry
  refine ⟨W,D,s,hY,?_⟩
  intro R j hj f hf
  rw [frame_integral_three_support_partition B hc h SP R j hj f hf,
    parabolic_cyclic_cover_expansion B h P R j hj f hf,
    simple_cyclic_cover_expansion B hc h R j hj f hf,hFormula R j f hf]
  rfl

end WP.V5.Stage1.CyclicUnfold
