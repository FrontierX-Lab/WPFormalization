import Papers.WP.Proof.Local.CarrierPartition.Partition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.CarrierPartition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleIntegral WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation
open WP.V5.Local.FixedTuple
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

theorem quotient_nonannular_carrier_partition (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle (sourceGroup B.surface h)) :
    quotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr=
      ∑' Y : CarrierImage B hc SP, quotientTupleSum (sourceGroup B.surface h) R j
        (ambientPhysicalTupleSubset B hc h SP Y.val j)
        (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr := by
  induction fr using Quotient.inductionOn with
  | h x => exact nonannular_tuple_carrier_partition B hc h SP R j x f

/-- Actual OUTER physical-carrier spatial integral partition. Countability
is derived for the original carrier-image family, and measurability is
proved on the SAME PSL frame quotient before Tonelli is applied. This is
not a WP-moduli or arbitrary-class Mirzakhani identity. -/
theorem nonannular_carrier_integral_partition (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      ∑' Y : CarrierImage B hc SP, ∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
        (ambientPhysicalTupleSubset B hc h SP Y.val j)
        (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr
          ∂frameMeasure (sourceGroup B.surface h) := by
  let := carrierImage_countable B hc SP h
  calc
    _ = ∫⁻ fr, ∑' Y : CarrierImage B hc SP, quotientTupleSum (sourceGroup B.surface h) R j
        (ambientPhysicalTupleSubset B hc h SP Y.val j)
        (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr
          ∂frameMeasure (sourceGroup B.surface h) := by
      apply lintegral_congr
      intro fr
      exact quotient_nonannular_carrier_partition B hc h SP R j f fr
    _ = _ := lintegral_tsum (fun Y => (measurable_ambientPhysical_observable B hc h SP Y.val R j f hf).aemeasurable)

end WP.V5.Local.CarrierPartition
