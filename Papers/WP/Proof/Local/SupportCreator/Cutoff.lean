import Papers.WP.Proof.Local.SupportCreator.Bounded
import Papers.WP.Proof.Local.PhysicalReindex.Integral
import Papers.WP.Proof.Local.CarrierIntegrability.Signed
import Papers.WP.Proof.Local.PositiveTupleSplit.Whole

/-! Actual physical-support cutoff. The NN source and complete subgroup
cover formulas are used at their true measures; no finite-area assertion on
the complete Href cover is made. -/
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
open WP.V5.Local.FixedTuple WP.V5.Local.TupleAnnular WP.V5.Local.PhysicalReindex
open WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.CarrierIntegrability
open WP.V5.Local.SupportEquivalence WP.V5.Local.FrameHaar WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

/-- Outside the OWN produced same-image perimeter budget, every actual
physical-support/window term vanishes BEFORE any integration. -/
theorem tupleSum_zero_outside_budget (P : SupportingPieceClassics B hc)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (Y : Set B.surface.Point)
    (hY : ¬BoundedSupportImage B hc h l R j Y)
    (f : (Fin j→PSL2)→ℝ≥0∞) (x : PSL2) :
    tupleSum (sourceGroup B.surface h) R j (ambientPhysicalTupleSubset B hc h P Y j) f x=0 := by
  unfold tupleSum
  apply ENNReal.tsum_eq_zero.mpr
  intro a
  by_cases hs : a∈ambientPhysicalTupleSubset B hc h P Y j
  · by_cases hx : x∈windowFrames (sourceGroup B.surface h) R j a
    · exact (hY (supported_window_bounded_any_creator B hc h l P R hR j a x hx Y hs)).elim
    · simp only [hs,ite_true,Set.indicator_of_notMem hx]
  · simp only [hs,ite_false]

theorem quotientTupleSum_zero_outside_budget (P : SupportingPieceClassics B hc)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (Y : Set B.surface.Point)
    (hY : ¬BoundedSupportImage B hc h l R j Y)
    (f : (Fin j→PSL2)→ℝ≥0∞) (fr : FrameBundle (sourceGroup B.surface h)) :
    quotientTupleSum (sourceGroup B.surface h) R j (ambientPhysicalTupleSubset B hc h P Y j)
      (ambientPhysicalTupleSubset_invariant B hc h P Y j) f fr=0 := by
  induction fr using Quotient.inductionOn with
  | h x =>
    exact tupleSum_zero_outside_budget B hc h l P R hR j Y hY f x

/-- The true complete Href cover has zero NN fibre outside that physical
budget. Its area and total frame measure may be infinite. -/
theorem complete_cover_NN_zero_outside_budget (P : SupportingPieceClassics B hc)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) (R : ℝ) (hR : 0≤R) (j : ℕ)
    (hY : ¬BoundedSupportImage B hc h l R j (filledInterior B hc h W D P s))
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr,quotientTupleSum
      (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) R j
      (ambientSupportSubset B hc h W D P s j)
      (local_support_conjugation_invariant B hc h W D P s j) f fr
      ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)))=0 := by
  rw [←physical_support_orbital_integral B hc h W D P l s fixedFrameHaarGeometry R j f hf]
  simp_rw [quotientTupleSum_zero_outside_budget B hc h l P R hR j _ hY f]
  exact lintegral_zero

/-- The original signed carrier fibre is integrable and zero outside the
actual budget. Integrability is PRODUCED from the zero absolute NN fibre,
without a finite-Href measure or default-zero Bochner convention. -/
theorem carrier_signed_zero_outside_budget (P : SupportingPieceClassics B hc)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (s : SupportCluster B hc h W D) (R : ℝ) (hR : 0≤R) (j : ℕ)
    (hY : ¬BoundedSupportImage B hc h l R j (filledInterior B hc h W D P s))
    (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) :
    Integrable (signedQuotientTupleSum
      (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) R j
      (ambientSupportSubset B hc h W D P s j)
      (local_support_conjugation_invariant B hc h W D P s j) f)
      (frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) ∧
    carrierFrameIntegral B hc h P W D s R j f=0 := by
  have ha:=complete_cover_NN_zero_outside_budget B hc h l P W D s R hR j hY
    (fun a=>ENNReal.ofReal |f a|) hf.abs.ennreal_ofReal
  have hp:=complete_cover_NN_zero_outside_budget B hc h l P W D s R hR j hY
    (fun a=>ENNReal.ofReal (f a)) hf.ennreal_ofReal
  have hn:=complete_cover_NN_zero_outside_budget B hc h l P W D s R hR j hY
    (fun a=>ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal
  have parts:=signed_integral_parts _ R j _ _ f hf _ (by rw [ha]; exact ENNReal.zero_ne_top)
  refine ⟨parts.1,?_⟩
  unfold carrierFrameIntegral
  rw [parts.2,hp,hn]
  simp

end WP.V5.SupportCreator
