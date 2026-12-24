import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.Choice
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootSourceAttachment.Attachment

/-! A genuine actual class law on the original q-star support. Source label
escape is an explicitly displayed already-proved OWN input, never a result
field or a substitute for the full Source cylinder law. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ENNReal
namespace WP.V5.Brownian.BC.InfiniteAreaClassLaw
open MeasureTheory Set Common VertexRoot GraftRealizationProposal QInfiniteRealization
open ReviewedGraftGeometry InfiniteGraftBorel RootSourceAttachment RootPrefixGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

def supportedSeedLaw (S : ClassicalSpineSource halfType) : Measure SupportedSeed :=
  (infiniteStarLaw S).comap Subtype.val

def infiniteClassLaw (R : SupportedRealizations) (S : ClassicalSpineSource halfType) : Measure ProperGHP :=
  (supportedSeedLaw S).map (supportedGraftClass R)

theorem supportedSeedLaw_map_val (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    (supportedSeedLaw S).map Subtype.val=infiniteStarLaw S := by
  unfold supportedSeedLaw
  have h := map_comap_subtype_coe measurableSet_seedSupport (infiniteStarLaw S)
  change ((infiniteStarLaw S).comap (Subtype.val : SupportedSeed → InfiniteStarSeed)).map Subtype.val=_ at h
  rw [h]
  exact Measure.restrict_eq_self_of_ae_mem (actual_infiniteStarLaw_ae_seedSupport S he)

theorem supportedSeedLaw_probability (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    IsProbabilityMeasure (supportedSeedLaw S) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
  rw [supportedSeedLaw_map_val S he,←actual_complete_source_attachment_law S]
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  let := NativeLawClosure.native_infiniteCompleteDecorationLaw_probability
  exact (Measure.isProbabilityMeasure_map_iff measurable_attachSource.aemeasurable).mpr inferInstance

theorem infiniteClassLaw_probability (C : QuotientClassicalGeometry) (R : SupportedRealizations)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    IsProbabilityMeasure (infiniteClassLaw R S) := by
  let := supportedSeedLaw_probability S he
  exact (Measure.isProbabilityMeasure_map_iff (measurable_supportedGraftClass C R).aemeasurable).mpr inferInstance

def seedClassKernel (R : SupportedRealizations) (d : InfiniteStarSeed) : Measure ProperGHP := by
  classical
  exact if h : SeedSupport d then Measure.dirac (supportedGraftClass R ⟨d,h⟩) else 0

@[fun_prop] theorem measurable_seedClassKernel (C : QuotientClassicalGeometry) (R : SupportedRealizations) :
    Measurable (seedClassKernel R) := by
  classical
  exact Measurable.dite (Measure.measurable_dirac.comp (measurable_supportedGraftClass C R))
    measurable_const measurableSet_seedSupport

theorem seedClassKernel_eq_any (C : QuotientClassicalGeometry) (R : SupportedRealizations)
    (d : InfiniteStarSeed) (hd : SeedSupport d)
    (E : GraftDevelopingRealization (infiniteGraftedData d)) :
    seedClassKernel R d=Measure.dirac (nativeClass C d E) := by
  rw [seedClassKernel,dite_eq_left hd,supportedGraftClass_eq_native C R ⟨d,hd⟩ E]

theorem infiniteClassLaw_eq_bind (C : QuotientClassicalGeometry) (R : SupportedRealizations)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M) :
    infiniteClassLaw R S=(infiniteStarLaw S).bind (seedClassKernel R) := by
  rw [←supportedSeedLaw_map_val S he]
  have h : ((supportedSeedLaw S).map (Subtype.val : SupportedSeed → InfiniteStarSeed)).bind
      (seedClassKernel R) = (supportedSeedLaw S).bind (fun d => seedClassKernel R d.val) := by
    unfold Measure.bind
    rw [Measure.map_map (measurable_seedClassKernel C R) measurable_subtype_coe]
    rfl
  rw [h]
  have hk : (fun d : SupportedSeed => seedClassKernel R d.val)=
      fun d => Measure.dirac (supportedGraftClass R d) := by
    funext d
    exact dite_eq_left d.property
  rw [hk,Measure.bind_dirac_eq_map _ (measurable_supportedGraftClass C R)]
  rfl

end WP.V5.Brownian.BC.InfiniteAreaClassLaw
