import Papers.WP.Proof.Local.PhysicalReindex.Sum
import Papers.WP.Proof.Local.SupportEvent.Haar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEquivalence WP.V5.Local.TupleIntegral
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Exact fixed-PHYSICAL-support spatial orbital integral on the SAME actual
ambient source and actual complete subgroup cover. The full coset reindex
is proved before Haar19 is applied. Neither side is an arbitrary carrier
observable or counting measure. No finite coarea is imposed on the cover.
This remains a spatial identity, not WP moduli/per-class Mirzakhani integration. -/
theorem physical_support_orbital_integral (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) (FH : FixedFrameHaarGeometry)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
      (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
      (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f fr
        ∂frameMeasure (sourceGroup B.surface h))=
      ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
        R j (ambientSupportSubset B hc h W D SP s j)
        (local_support_conjugation_invariant B hc h W D SP s j) f fr
          ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) := by
  rw [frameMeasure_eq_restricted_modelHaar,lintegral_map
    (measurable_ambientPhysical_observable B hc h SP (filledInterior B hc h W D SP s) R j f hf)
    (continuous_frameProjection (sourceGroup B.surface h)).measurable]
  change (∫⁻ x in frameFundamentalSet (sourceGroup B.surface h),
    tupleSum (sourceGroup B.surface h) R j
      (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j) f x ∂modelFrameHaar)=_
  calc
    _ = ∫⁻ x in frameFundamentalSet (sourceGroup B.surface h),
      ∑' q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s,
        tupleSum (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
          R j (ambientSupportSubset B hc h W D SP s j) f ((q.out : PSL2)⁻¹*x) ∂modelFrameHaar := by
      apply lintegral_congr
      intro x
      exact physical_support_tuple_coset_sum B hc h W D SP l s R j x f
    _ = _ := physical_support_fiber_unfolding B hc h W D SP s FH R j f hf

end WP.V5.Local.PhysicalReindex
