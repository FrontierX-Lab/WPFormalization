import Papers.WP.Proof.Local.OverlapSpatial.Reindex
import Papers.WP.Proof.Local.RecordTwoRootUnfolding.Product

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.OverlapSpatial
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.FiberLocalization
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.OverlapCover
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- The exact actual record kernel clipped at both genuine R/2 collars. -/
def clippedRecordKernel (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞)
    (Y : PhysicalBoundedCarrier B hc SP (overlapBudget R j) (overlapBudget R j)) :
    FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val×
      FrameBundle (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val→ℝ≥0∞:=
  let K:=(starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val
  let E:=CountedCollar.recordRootRegion B hc l beta h SP (overlapBudget R j) (overlapBudget R j) Y (R/2)
  (E×ˢE).indicator (JointTupleKernel.quotientJointTupleSum K R j F)

theorem measurable_clippedRecordKernel (R : ℝ) (j : ℕ)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (Y : PhysicalBoundedCarrier B hc SP (overlapBudget R j) (overlapBudget R j)) :
    Measurable (clippedRecordKernel B hc h l beta SP R j F Y):=by
  let q:=carrierRecord B hc l beta SP Y.val
  let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
  let K:=(starGroup B hc l beta h q).val
  have hE : MeasurableSet (CountedCollar.recordRootRegion B hc l beta h SP
      (overlapBudget R j) (overlapBudget R j) Y (R/2)):=
    (measurable_frameBase K) (measurableSet_coreNeighborhood K S.domain
      (source_core_invariant S K rfl) (R/2))
  exact (JointTupleKernel.measurable_quotientJointTupleSum K R j F hF).indicator (hE.prod hE)

private theorem measurable_coset_kernel (Gamma K : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (F : FrameBundle K×FrameBundle K→ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun p : PSL2×PSL2=>∑'q : Deck Gamma⧸H,∑'r : Deck Gamma⧸H,
      F (frameProjection K ((q.out : PSL2)⁻¹*p.1),frameProjection K ((r.out : PSL2)⁻¹*p.2))):=by
  let :=frameBundle_t2 K
  let :=frameBundle_secondCountable K
  let : DiscreteTopology (Deck Gamma):=Gamma.property.1
  let : Countable (Deck Gamma):=inferInstance
  let : Countable (Deck Gamma⧸H):=(QuotientGroup.mk_surjective (s:=H)).countable
  apply Measurable.tsum
  intro q
  apply Measurable.tsum
  intro r
  exact hF.comp (((continuous_frameProjection K).comp (continuous_const.mul continuous_fst)).prodMk
    ((continuous_frameProjection K).comp (continuous_const.mul continuous_snd))).measurable

/-- Exact PRODUCT Haar unfolding of the full actual code sum. Both cosets,
all bounded carriers and all ordered tuple multiplicities are retained. -/
theorem actual_code_integral_eq_record_collar_sum (FH : FixedFrameHaarGeometry)
    (R : ℝ) (j : ℕ) (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻z in frameFundamentalSet (sourceGroup B.surface h),
      ∫⁻w in frameFundamentalSet (sourceGroup B.surface h),
        ∑'c : PairCode B hc h l beta SP R j,activeCodeWeight B hc h l beta SP z w F c
          ∂modelFrameHaar ∂modelFrameHaar)=
    CountedCollar.twoRootIntegralSum B hc l beta h SP (overlapBudget R j) (overlapBudget R j) (R/2)
      (fun Y=>JointTupleKernel.quotientJointTupleSum
        (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val R j F):=by
  let Gamma:=sourceGroup B.surface h
  let Pool:=PhysicalBoundedCarrier B hc SP (overlapBudget R j) (overlapBudget R j)
  let : Finite Pool:=physicalBoundedCarrier_finite B hc l beta SP (overlapBudget R j) (overlapBudget R j)
  let : Countable Pool:=inferInstance
  let : Measure.IsHaarMeasure modelFrameHaar:=FH.haar
  let J (Y : Pool) (p : PSL2×PSL2) : ℝ≥0∞:=
    let H:=RecordProduct.recordSubgroup B hc h l beta SP Y.val
    let K:=(starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val
    ∑'q : Deck Gamma⧸H,∑'r : Deck Gamma⧸H,
      clippedRecordKernel B hc h l beta SP R j F Y
        (frameProjection K ((q.out : PSL2)⁻¹*p.1),frameProjection K ((r.out : PSL2)⁻¹*p.2))
  have hJ (Y : Pool) : Measurable (J Y):=measurable_coset_kernel Gamma _ _ _
    (measurable_clippedRecordKernel B hc h l beta SP R j F hF Y)
  simp_rw [actual_code_sum_eq_clipped_coset_kernel]
  change (∫⁻z in frameFundamentalSet Gamma,∫⁻w in frameFundamentalSet Gamma,
    ∑'Y : Pool,J Y (z,w) ∂modelFrameHaar ∂modelFrameHaar)=_
  have inner (z : PSL2) :
      (∫⁻w in frameFundamentalSet Gamma,∑'Y : Pool,J Y (z,w) ∂modelFrameHaar)=
        ∑'Y : Pool,∫⁻w in frameFundamentalSet Gamma,J Y (z,w) ∂modelFrameHaar:=
    lintegral_tsum (fun Y=>((hJ Y).comp (measurable_const.prodMk measurable_id)).aemeasurable)
  simp_rw [inner]
  rw [lintegral_tsum (fun Y=>(hJ Y).lintegral_prod_right'.aemeasurable)]
  apply tsum_congr
  intro Y
  exact RecordProduct.actual_record_two_root_coset_unfolding B hc h l beta SP FH Y.val
    (clippedRecordKernel B hc h l beta SP R j F Y)
    (measurable_clippedRecordKernel B hc h l beta SP R j F hF Y)

/-- The ORIGINAL physical overlap observable, integrated at both original
root frames, is bounded by the actual counted record collar integrals. No
measurable carrier/encoder choice is assumed. -/
theorem original_overlap_integral_le_record_collar_sum (FH : FixedFrameHaarGeometry)
    (R : ℝ) (j : ℕ) (hj : 1≤j) (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻z in frameFundamentalSet (sourceGroup B.surface h),
      ∫⁻w in frameFundamentalSet (sourceGroup B.surface h),
        ∑'p : SourcePair B hc h SP R j z w,
          F (readTuple (sourceGroup B.surface h) j z p.val.1)
            (readTuple (sourceGroup B.surface h) j w p.val.2)
          ∂modelFrameHaar ∂modelFrameHaar)≤
    CountedCollar.twoRootIntegralSum B hc l beta h SP (overlapBudget R j) (overlapBudget R j) (R/2)
      (fun Y=>JointTupleKernel.quotientJointTupleSum
        (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val R j F):=by
  rw [←actual_code_integral_eq_record_collar_sum B hc h l beta SP FH R j F hF]
  apply lintegral_mono
  intro z
  apply lintegral_mono
  intro w
  exact original_overlap_sum_le_actual_code_sum B hc h l beta SP R j hj z w F

end WP.V5.Stage1.OverlapSpatial
