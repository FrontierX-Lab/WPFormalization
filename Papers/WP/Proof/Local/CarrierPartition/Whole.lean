import Papers.WP.Proof.Local.CarrierPartition.Outer
import Papers.WP.Proof.Local.CarrierPartition.Presentation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Local.CarrierPartition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleIntegral WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation
open WP.V5.Local.FixedTuple WP.V5.Local.PhysicalReindex WP.V5.Local.SupportEquivalence
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.FilledComponent
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Complete NONNEGATIVE spatial carrier-unfolding formula, with one actual
word-cluster presentation of EACH physical carrier fixed BEFORE every
radius, arity and full-frame test. The presentation existence is proved from
the original finite primitive catalogue. Every RHS summand is the actual
complete Href cover's full physical-support tuple observable, already
geometrically identified with full-word-hull on the same native finite core.
This formula does not integrate over WP moduli or assert fiber bounds. -/
theorem exists_whole_physical_carrier_unfolding (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (FH : FixedFrameHaarGeometry) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (E : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (E Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (E Y) SP (s Y)) ∧
      ∀ (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞), Measurable f →
      (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr ∂frameMeasure (sourceGroup B.surface h))=
        ∑' Y : CarrierImage B hc SP, ∫⁻ fr, quotientTupleSum
          (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))
          R j (ambientSupportSubset B hc h (W Y) (E Y) SP (s Y) j)
          (local_support_conjugation_invariant B hc h (W Y) (E Y) SP (s Y) j) f fr
            ∂frameMeasure (subgroupSurface (sourceGroup B.surface h)
              (referenceStabilizer B hc h (W Y) (E Y) SP (s Y))) := by
  choose W E s hY using carrierImage_has_word_presentation B hc h SP
  refine ⟨W,E,s,hY,?_⟩
  intro R j f hf
  rw [nonannular_carrier_integral_partition B hc h SP R j f hf]
  apply tsum_congr
  intro Y
  rw [hY Y]
  exact physical_support_orbital_integral B hc h (W Y) (E Y) SP l (s Y) FH R j f hf

end WP.V5.Local.CarrierPartition
