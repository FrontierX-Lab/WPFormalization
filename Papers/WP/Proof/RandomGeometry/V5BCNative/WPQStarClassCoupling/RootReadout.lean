import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.Attachment
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Length
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootSourceAttachment.Realization

/-! The original cemetery/full-Source carrier is retained. Its cemetery
readout is zero measure; the actual root law has no cemetery mass. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ENNReal
namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open MeasureTheory Set Common VertexRoot StarFactor PhysicalLabelCutoff RootPrefixGeometry RootSourceAttachment
open InfiniteAreaClassLaw QInfiniteRealization WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Statements WP.V5.MeasuredGeometry

def rootClassKernel (R : SupportedRealizations) (p : RootSourcePair) : Measure ProperGHP :=
  Sum.elim (fun _ : Unit × Spine (Real.pi/2) => 0) (completeClassKernel R)
    (MeasurableEquiv.sumProdDistrib Unit CompleteDecoration (Spine (Real.pi/2)) p)

@[fun_prop] theorem measurable_rootClassKernel (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) : Measurable (rootClassKernel R) :=
  (measurable_const.sumElim (measurable_completeClassKernel C R)).comp
    (MeasurableEquiv.sumProdDistrib Unit CompleteDecoration (Spine (Real.pi/2))).measurable

theorem complete_source_live_embedding (S : ClassicalSpineSource halfType) :
    (infiniteCompleteDecorationLaw.prod (S.probability : Measure (Spine (Real.pi/2)))).map
      (fun p : CompleteDecoration × Spine (Real.pi/2) => ((Sum.inr p.1,p.2) : RootSourcePair))=rootSourceLaw S := by
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  let : IsProbabilityMeasure infiniteCompleteDecorationLaw :=
    NativeLawClosure.native_infiniteCompleteDecorationLaw_probability
  let : IsFiniteMeasure infiniteCompleteDecorationLaw := ⟨by
    rw [show infiniteCompleteDecorationLaw univ=1 from measure_univ]
    exact ENNReal.one_lt_top⟩
  let : SigmaFinite infiniteCompleteDecorationLaw := IsFiniteMeasure.toSigmaFinite _
  let : SFinite infiniteCompleteDecorationLaw := inferInstance
  have h := Measure.map_prod_map infiniteCompleteDecorationLaw
    (S.probability : Measure (Spine (Real.pi/2)))
    (measurable_inr : Measurable (Sum.inr : CompleteDecoration → CompleteWithCemetery))
    (measurable_id : Measurable (id : Spine (Real.pi/2) → Spine (Real.pi/2)))
  erw [Measure.map_id] at h
  exact h.symm

theorem rootSource_class_law (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    (rootSourceLaw S).bind (rootClassKernel R)=infiniteClassLaw R S := by
  rw [←complete_source_live_embedding S]
  unfold Measure.bind
  erw [Measure.map_map (measurable_rootClassKernel C R) (measurable_inr.prodMap measurable_id)]
  change (infiniteCompleteDecorationLaw.prod S.probability).bind (completeClassKernel R)=_
  exact actual_complete_source_class_law C R S he

theorem rootSource_seedSupport_ae (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    ∀ᵐ p ∂rootSourceLaw S,∃ d : CompleteDecoration,
      p.1=Sum.inr d ∧ SeedSupport (attachSource d p.2) := by
  have hi : MeasurableEmbedding (Sum.inr : CompleteDecoration → CompleteWithCemetery) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  rw [←complete_source_live_embedding S]
  erw [(hi.prodMap .id).ae_map_iff]
  filter_upwards [actual_complete_source_support_ae S he] with p hp
  exact ⟨p.1,rfl,hp⟩

theorem rootSource_kernel_probability_ae (R : SupportedRealizations)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    ∀ᵐ p ∂rootSourceLaw S,IsProbabilityMeasure (rootClassKernel R p) := by
  have hi : MeasurableEmbedding (Sum.inr : CompleteDecoration → CompleteWithCemetery) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  rw [←complete_source_live_embedding S]
  erw [(hi.prodMap .id).ae_map_iff]
  filter_upwards [actual_complete_source_support_ae S he] with p hp
  change SeedSupport (attachSource p.1 p.2) at hp
  change IsProbabilityMeasure (seedClassKernel R (attachSource p.1 p.2))
  rw [seedClassKernel,dite_eq_left hp]
  infer_instance

end WP.V5.Brownian.BC.WPQStarClassCoupling
