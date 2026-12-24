import Papers.WP.Proof.Local.CarrierIntegrability.Bound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Local.CarrierIntegrability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEquivalence WP.V5.Local.TupleIntegral WP.V5.Local.SupportConjugation WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- One actual presentation family works for ALL bounded real Borel tests,
and the sum of its literal absolute-value full-support fiber integrals is
FINITE. This is derived from the actual nonnegative orbital identity and
the uniform primitive-window cap on the finite-area ORIGINAL source; no
integrability or expected-count inequality is inserted as a premise. -/
theorem exists_absolute_carrier_summability (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (FH : FixedFrameHaarGeometry) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (E : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (E Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (E Y) SP (s Y)) ∧
      ∀ (R : ℝ), 0≤R → ∀ (j : ℕ) (f : (Fin j → PSL2) → ℝ), Measurable f →
      ∀ (C : ℝ), (∀ a, |f a|≤C) →
      (∑' Y : CarrierImage B hc SP, ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))
        R j (ambientSupportSubset B hc h (W Y) (E Y) SP (s Y) j)
        (local_support_conjugation_invariant B hc h (W Y) (E Y) SP (s Y) j)
        (fun a => ENNReal.ofReal |f a|) fr
          ∂frameMeasure (subgroupSurface (sourceGroup B.surface h)
            (referenceStabilizer B hc h (W Y) (E Y) SP (s Y))))<⊤ := by
  obtain ⟨W,E,s,hY,hFormula⟩ := exists_whole_physical_carrier_unfolding B hc h SP l FH
  refine ⟨W,E,s,hY,?_⟩
  intro R hR j f hf C hC
  rw [←hFormula R j (fun a => ENNReal.ofReal |f a|) hf.abs.ennreal_ofReal]
  exact nonannular_absolute_integral_lt_top B hc h SP l R hR j f C hC

end WP.V5.Local.CarrierIntegrability
