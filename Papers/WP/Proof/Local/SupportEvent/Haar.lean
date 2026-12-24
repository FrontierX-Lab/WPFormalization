import Papers.WP.Proof.Local.SupportEvent.Zero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.SupportEvent
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.CosetUnfolding WP.V5.Local.SupportCosets
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEquivalence WP.V5.Local.TupleIntegral
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Direct actual physical-support Haar19, using pure catalogue conjugacy.
No native core/spin/cut witnesses or external classical theorem is needed
for this spatial index identity; intrinsic-fullness interpretation remains
the separate genuine geometric equivalence. Infinite cover coarea is allowed.
This is NOT an outer-carrier or WP/Mirzakhani identity. -/
theorem physical_support_fiber_unfolding (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (s : SupportCluster B hc h W D) (FH : FixedFrameHaarGeometry)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in frameFundamentalSet (sourceGroup B.surface h),
      ∑' q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s,
        tupleSum (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
          R j (ambientSupportSubset B hc h W D SP s j) f ((q.out : PSL2)⁻¹*x) ∂modelFrameHaar)=
      ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
        R j (ambientSupportSubset B hc h W D SP s j)
        (local_support_conjugation_invariant B hc h W D SP s j) f fr
          ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) :=
  actual_tuple_coset_unfolding FH (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)
    R j _ (local_support_conjugation_invariant B hc h W D SP s j) f hf

end WP.V5.Local.SupportEvent
