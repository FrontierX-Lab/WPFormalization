import Papers.WP.Proof.Local.SupportCreator.Bounded
import Papers.WP.Proof.Local.PositiveTupleExpansion.CarrierIndependent

/-! Cross-creator SIGNED transport on the same physical support. Local's
already-proved same-creator unfolding is reused, not reimplemented. Finite
ambient measure and possibly infinite complete Href cover are kept distinct. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
universe u v
namespace WP.V5.SupportCreator
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportEvent WP.V5.Local.CarrierPartition
open WP.V5.Local.FixedTuple WP.V5.Local.TupleAnnular WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicUnfold
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

include l in
/-- Original signed Href fibres for two ordinary creators/presentations of
the SAME physical Y are equal. Each complete-cover measure may be infinite;
the existing actual ambient unfolding supplies all required integrability. -/
theorem carrier_signed_cross_creator (P Q : SupportingPieceClassics B hc)
    (W V : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (E : WordRootFamily (sourceGroup B.surface h) V)
    (s : SupportCluster B hc h W D) (t : SupportCluster B hc h V E)
    (he : filledInterior B hc h W D P s=filledInterior B hc h V E Q t)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : (Fin j→PSL2)→ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a,|f a|≤C) :
    carrierFrameIntegral B hc h P W D s R j f=carrierFrameIntegral B hc h Q V E t R j f := by
  rw [←signed_physical_support_orbital_integral B hc h W D P l s R hR j f hf C hC,
    ←signed_physical_support_orbital_integral B hc h V E Q l t R hR j f hf C hC]
  have hS : ambientPhysicalTupleSubset B hc h P (filledInterior B hc h W D P s) j=
      ambientPhysicalTupleSubset B hc h Q (filledInterior B hc h V E Q t) j :=
    (congrArg (fun Y=>ambientPhysicalTupleSubset B hc h P Y j) he).trans
      (ambientPhysicalTupleSubset_creator_eq B hc h P Q _ j)
  apply integral_congr_ae
  filter_upwards [] with fr
  unfold signedQuotientTupleSum
  congr 1
  · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ hS]
  · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ hS]

/-- A fixed actual word presentation can use the genuinely constructed
creator without changing its SIGNED fibre. Only normal source geometry is
changed; the primitive tuple test and unnormalized frame measure are the old
ones, transported by the actual physical support identity. -/
theorem carrier_signed_eq_constructed (P : SupportingPieceClassics B hc)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a,|f a|≤C) :
    carrierFrameIntegral B hc h P W D s R j f=
      carrierFrameIntegral B hc h (WP.V5.Stage1.FinitePrimitive.originalSupportingPieces B hc l)
        W D s R j f :=
  carrier_signed_cross_creator B hc h l P _ W W D D s s
    (filledInterior_creator_eq B hc h W D P _ s) R hR j f hf C hC

end WP.V5.SupportCreator
