import Papers.WP.Proof.Local.CarrierIntegrability.Signed

noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierIntegrability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Integrability of the ORIGINAL signed nonannular primitive-window tuple
sum on the actual finite-area source. The generic parts lemma's finite
absolute-integral obligation is discharged here; none is an extra premise. -/
theorem source_signed_nonannular_integrable (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a|≤C) :
    Integrable (signedQuotientTupleSum (sourceGroup B.surface h) R j
      (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f)
        (frameMeasure (sourceGroup B.surface h)) :=
  (signed_integral_parts (sourceGroup B.surface h) R j _
    (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f hf _
    (nonannular_absolute_integral_lt_top B hc h SP l R hR j f C hC).ne).1

end WP.V5.Local.CarrierIntegrability
