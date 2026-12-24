import Papers.WP.Proof.Local.CarrierIntegrability.Signed
import Papers.WP.Proof.Local.TupleIntegral.WindowTests

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CarrierNormalizer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEquivalence WP.V5.Local.TupleIntegral WP.V5.Local.SupportConjugation WP.V5.Local.CarrierPartition
open WP.V5.Local.CarrierIntegrability
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The author's positive-order bounded-Borel WINDOW scope for the actual
signed spatial carrier unfolding. A single presentation family is selected
before radius/order/test. The actual zero extension is internally proved
bounded and Borel. Absolute summability is a conclusion; the complete
subgroup covers need not have finite area or embed in the source. -/
theorem positive_order_window_carrier_unfolding (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (FH : FixedFrameHaarGeometry) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (E : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (E Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (E Y) SP (s Y)) ∧
      ∀ (R : ℝ) (j : ℕ), 1 ≤ j → ∀ (f : WindowTuple R j → ℝ), Measurable f →
      ∀ (C : ℝ), (∀ a, |f a|≤C) →
      Summable (fun Y : CarrierImage B hc SP => ∫ fr, signedQuotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))
        R j (ambientSupportSubset B hc h (W Y) (E Y) SP (s Y) j)
        (local_support_conjugation_invariant B hc h (W Y) (E Y) SP (s Y) j) (extendWindowTest f) fr
          ∂frameMeasure (subgroupSurface (sourceGroup B.surface h)
            (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))) ∧
      (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (extendWindowTest f) fr ∂frameMeasure (sourceGroup B.surface h))=
        ∑' Y : CarrierImage B hc SP, ∫ fr, signedQuotientTupleSum
          (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))
          R j (ambientSupportSubset B hc h (W Y) (E Y) SP (s Y) j)
          (local_support_conjugation_invariant B hc h (W Y) (E Y) SP (s Y) j) (extendWindowTest f) fr
            ∂frameMeasure (subgroupSurface (sourceGroup B.surface h)
              (referenceStabilizer B hc h (W Y) (E Y) SP (s Y))) := by
  obtain ⟨W,E,s,hY,hFormula⟩ := exists_signed_physical_carrier_unfolding B hc h SP l FH
  refine ⟨W,E,s,hY,?_⟩
  intro R j hj f hf C hC
  by_cases hR : 0 ≤ R
  · apply hFormula R hR j (extendWindowTest f) (measurable_extendWindowTest f hf) (max C 0)
    intro a
    have hb := extendWindowTest_bound f (max C 0) (le_max_right C 0)
      (fun t => (show ‖f t‖ ≤ C from (Real.norm_eq_abs _).symm ▸ hC t).trans (le_max_left C 0)) a
    simpa only [Real.norm_eq_abs] using hb
  · have hWindow (a : Fin j → PSL2) : a ∉ tupleWindow R j := by
      intro ha
      let i : Fin j := ⟨0,by omega⟩
      have hp : displacement (a i) ≤ R := ha i
      exact hR (le_trans (show 0 ≤ displacement (a i) from dist_nonneg) hp)
    have hfzero : extendWindowTest f = fun _ => 0 := by
      funext a
      simp only [extendWindowTest, dite_eq_right (hWindow a)]
    have hzsum (Gamma : SurfaceGroup) (S : Set (PrimitiveDeckTuple Gamma j))
        (hS : ConjugationInvariant Gamma j S) :
        signedQuotientTupleSum Gamma R j S hS (fun _ => 0) = fun _ => 0 := by
      funext fr
      induction fr using Quotient.inductionOn with
      | h x =>
        change signedQuotientTupleSum Gamma R j S hS (fun _ => 0) (frameProjection Gamma x) = 0
        rw [signedQuotientTupleSum_projection]
        simp
    simp only [hfzero, hzsum, integral_zero, summable_zero, tsum_zero, and_self]

end WP.V5.Stage1.CarrierNormalizer
