import Papers.WP.Proof.Local.OverlapStatistic.Partition
import Papers.WP.Proof.Local.PhysicalCarrierPairs.Double
import Papers.WP.Proof.Local.OverlapSpatial.PositiveCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.OverlapStatistic

/-- Nonnegative two-index integration, including zero and infinite masses.
Only the actual separate Borel observables are required. -/
theorem pair_tsum_lintegral {alpha : Type u} {beta : Type v}
    {iota : Type w} {kappa : Type z} [MeasurableSpace alpha] [MeasurableSpace beta]
    [Countable iota] [Countable kappa] (mu : Measure alpha) (nu : Measure beta)
    (K : iota→kappa→ℝ≥0∞) (F : iota→alpha→ℝ≥0∞) (G : kappa→beta→ℝ≥0∞)
    (hF : ∀i,Measurable (F i)) (hG : ∀j,Measurable (G j)) :
    (∫⁻x,∫⁻y,∑'i,∑'j,K i j*F i x*G j y ∂nu ∂mu)=
      ∑'i,∑'j,K i j*(∫⁻x,F i x ∂mu)*(∫⁻y,G j y ∂nu):=by
  have inner (x : alpha) :
      (∫⁻y,∑'i,∑'j,K i j*F i x*G j y ∂nu)=
        ∑'i,∑'j,K i j*F i x*(∫⁻y,G j y ∂nu):=by
    rw [lintegral_tsum (fun i=>(Measurable.tsum (fun j=>(hG j).const_mul (K i j*F i x))).aemeasurable)]
    apply tsum_congr
    intro i
    rw [lintegral_tsum (fun j=>((hG j).const_mul (K i j*F i x)).aemeasurable)]
    apply tsum_congr
    intro j
    exact lintegral_const_mul _ (hG j)
  simp_rw [inner]
  rw [lintegral_tsum (fun i=>(Measurable.tsum
    (fun j=>((hF i).const_mul (K i j)).mul_const _)).aemeasurable)]
  apply tsum_congr
  intro i
  rw [lintegral_tsum (fun j=>(((hF i).const_mul (K i j)).mul_const _).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_mul_const _ ((hF i).const_mul (K i j)),lintegral_const_mul _ (hF i)]

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent WP.V5.Local.TupleIntegral
open WP.V5.BoundedCodes WP.V5.Stage1.OverlapCover WP.V5.Stage1.OverlapSpatial
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc)

/-- The ORIGINAL physical carrier fibre uses the SAME actual ambient Haar
fundamental domain; the existing literal frame measure is only unfolded. -/
theorem physical_carrier_fibre_eq_original_frame_integral
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (Y : CarrierImage B hc SP) :
    physicalCarrierFibre B hc h SP R j f Y=
      ∫⁻x in frameFundamentalSet (sourceGroup B.surface h),
        tupleSum (sourceGroup B.surface h) R j (ambientPhysicalTupleSubset B hc h SP Y.val j) f x
          ∂modelFrameHaar:=by
  unfold physicalCarrierFibre
  rw [frameMeasure_eq_restricted_modelHaar,lintegral_map
    (measurable_ambientPhysical_observable B hc h SP Y.val R j f hf)
    (continuous_frameProjection (sourceGroup B.surface h)).measurable]
  rfl

/-- Exact ORIGINAL overlapping physical-carrier pair statistic, with its
actual two ambient quotient-frame integrals. Every ordered original tuple
pair contributes once to the literal overlap event, even when its two
carriers coincide. No measurable decoder or record identity is assumed. -/
theorem physical_overlap_statistic_eq_source_integral
    (R : ℝ) (j : ℕ) (f g : (Fin j→PSL2)→ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∑'Y : CarrierImage B hc SP,∑'Z : CarrierImage B hc SP,
      (if ¬Disjoint Y.val Z.val then 1 else 0)*
        physicalCarrierFibre B hc h SP R j f Y*physicalCarrierFibre B hc h SP R j g Z)=
      sourceOverlapIntegral B hc h SP R j (fun a b=>f a*g b):=by
  let Gamma:=sourceGroup B.surface h
  let : Countable (CarrierImage B hc SP):=carrierImage_countable B hc SP h
  let F (Y : CarrierImage B hc SP) (x : PSL2) : ℝ≥0∞:=
    tupleSum Gamma R j (ambientPhysicalTupleSubset B hc h SP Y.val j) f x
  let G (Z : CarrierImage B hc SP) (y : PSL2) : ℝ≥0∞:=
    tupleSum Gamma R j (ambientPhysicalTupleSubset B hc h SP Z.val j) g y
  have hF (Y : CarrierImage B hc SP) : Measurable (F Y):=measurable_tupleSum _ _ _ _ _ hf
  have hG (Z : CarrierImage B hc SP) : Measurable (G Z):=measurable_tupleSum _ _ _ _ _ hg
  simp_rw [physical_carrier_fibre_eq_original_frame_integral B hc h SP R j f hf,
    physical_carrier_fibre_eq_original_frame_integral B hc h SP R j g hg]
  rw [←pair_tsum_lintegral (modelFrameHaar.restrict (frameFundamentalSet Gamma))
    (modelFrameHaar.restrict (frameFundamentalSet Gamma))
    (fun Y Z : CarrierImage B hc SP=>if ¬Disjoint Y.val Z.val then 1 else 0) F G hF hG]
  unfold sourceOverlapIntegral
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  exact physical_overlap_pair_tuple_partition B hc h SP R j x y f g

end WP.V5.Stage1.OverlapStatistic
