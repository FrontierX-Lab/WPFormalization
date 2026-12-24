import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicSigned
import Papers.WP.Proof.Local.CyclicTupleUnfolding.SimpleSigned
import Papers.WP.Proof.Local.PositiveTupleSplit.Whole

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.CarrierPartition WP.V5.Local.CarrierIntegrability
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportConjugation
open WP.V5.Local.FilledComponent WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The literal signed primitive-tuple fibre of the ACTUAL complete cyclic
cover. Its measure is not replaced by a finite-core or probability measure. -/
def cyclicSignedFrameFibre (Gamma : SurfaceGroup) (c : Deck Gamma)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ) : ℝ :=
  ∫ fr, signedQuotientTupleSum (subgroupSurface Gamma (Subgroup.zpowers c)) R j univ
    (univ_tuple_invariant _ j) f fr ∂frameMeasure (subgroupSurface Gamma (Subgroup.zpowers c))

/-- Positive-order SIGNED deterministic three-support expansion, with all
three terms genuinely unfolded into their SAME-source complete subgroup
covers. Cyclic orientations are internal, original simple curves are
unoriented, and the actual cusp labels are complete and distinct. Universal
cyclic model normalization and WP-moduli integration remain separate. -/
theorem exists_positive_three_support_signed_cover_expansion (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (D : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (D Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (D Y) SP (s Y)) ∧
      ∀ (R : ℝ), 0≤R → ∀ (j : ℕ), 0<j → ∀ (f : (Fin j → PSL2) → ℝ), Measurable f →
      ∀ C : ℝ, (∀ a, |f a|≤C) →
      Summable (fun gamma : SimpleCurve B => cyclicSignedFrameFibre (sourceGroup B.surface h)
        (sourceCurveAxis B.surface B.curves h gamma.val).deck R j f) ∧
      Summable (fun Y => carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j f) ∧
      (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j univ
        (univTupleSubset_invariant _ j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      (∑ i : Fin n, cyclicSignedFrameFibre (sourceGroup B.surface h) (P.generator i) R j f)+
      (∑' gamma : SimpleCurve B, cyclicSignedFrameFibre (sourceGroup B.surface h)
        (sourceCurveAxis B.surface B.curves h gamma.val).deck R j f)+
      ∑' Y, carrierFrameIntegral B hc h SP (W Y) (D Y) (s Y) R j f := by
  obtain ⟨W,D,s,hY,hFormula⟩ := exists_signed_physical_carrier_unfolding B hc h SP l
    WP.V5.Local.FrameHaar.fixedFrameHaarGeometry
  refine ⟨W,D,s,hY,?_⟩
  intro R hR j hj f hf C hC
  let _ : IsFiniteMeasure (frameMeasure (sourceGroup B.surface h)) := source_frame_finite B.surface hc h l
  obtain ⟨hSimpleSumm,hSimple⟩ := simple_signed_cyclic_cover_expansion B hc h R hR j hj f hf C hC
  obtain ⟨hCarrierSumm,hCarrier⟩ := hFormula R hR j f hf C hC
  refine ⟨hSimpleSumm,hCarrierSumm,?_⟩
  rw [signed_frame_three_support_partition B hc h SP l R hR j hj f hf C hC,
    parabolic_signed_cyclic_cover_expansion B h P R hR j hj f hf C hC,hSimple,hCarrier]
  rfl

end WP.V5.Stage1.CyclicUnfold
