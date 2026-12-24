import Papers.WP.Proof.Local.PositiveTupleExpansion.NegativeRadius
import Papers.WP.Proof.Local.PhysicalReindex.Integral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FixedTuple WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportEquivalence WP.V5.Local.SupportEvent
open WP.V5.Local.CarrierIntegrability WP.V5.Local.PhysicalReindex WP.V5.Local.FrameHaar
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicUnfold
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The SIGNED fixed-carrier orbital identity derives absolute integrability
on the complete Href cover from its original finite source. This makes I_f
independent of its word/cut presentation instead of assuming that equality. -/
theorem signed_physical_support_orbital_integral (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a,|f a|≤C) :
    (∫ fr,signedQuotientTupleSum (sourceGroup B.surface h) R j
      (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
      (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f fr
        ∂frameMeasure (sourceGroup B.surface h))=
      carrierFrameIntegral B hc h SP W D s R j f := by
  let _ : IsFiniteMeasure (frameMeasure (sourceGroup B.surface h)):=source_frame_finite B.surface hc h l
  have hA:=finite_source_absolute_subset_integral (sourceGroup B.surface h) R hR j
    (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
    (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f C hC
  have hD : (∫⁻ fr,quotientTupleSum
      (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) R j
      (ambientSupportSubset B hc h W D SP s j) (local_support_conjugation_invariant B hc h W D SP s j)
      (fun a=>ENNReal.ofReal |f a|) fr
      ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)))≠⊤ := by
    rw [←physical_support_orbital_integral B hc h W D SP l s fixedFrameHaarGeometry R j _ hf.abs.ennreal_ofReal]
    exact hA
  have hs:=signed_integral_parts (sourceGroup B.surface h) R j _
    (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f hf _ hA
  have hd:=signed_integral_parts
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) R j _
    (local_support_conjugation_invariant B hc h W D SP s j) f hf _ hD
  unfold carrierFrameIntegral
  rw [hs.2,hd.2,
    physical_support_orbital_integral B hc h W D SP l s fixedFrameHaarGeometry R j (fun a=>ENNReal.ofReal (f a)) hf.ennreal_ofReal,
    physical_support_orbital_integral B hc h W D SP l s fixedFrameHaarGeometry R j (fun a=>ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal]

theorem carrier_fibre_presentation_independent (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (W V : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W) (E : WordRootFamily (sourceGroup B.surface h) V)
    (s : SupportCluster B hc h W D) (t : SupportCluster B hc h V E)
    (he : filledInterior B hc h W D SP s=filledInterior B hc h V E SP t)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (f : (Fin j→PSL2)→ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a,|f a|≤C) :
    carrierFrameIntegral B hc h SP W D s R j f=carrierFrameIntegral B hc h SP V E t R j f := by
  rw [←signed_physical_support_orbital_integral B hc h W D SP l s R hR j f hf C hC,
    ←signed_physical_support_orbital_integral B hc h V E SP l t R hR j f hf C hC]
  apply integral_congr_ae
  filter_upwards [] with fr
  unfold signedQuotientTupleSum
  have heS:=congrArg (fun Y=>ambientPhysicalTupleSubset B hc h SP Y j) he
  congr 1
  · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ heS]
  · rw [quotientTupleSum_eq_of_subset_eq _ R j _ _ _ _ heS]

end WP.V5.Stage1.CyclicModels
