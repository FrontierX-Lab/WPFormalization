import Papers.WP.Proof.Local.ConformalWitness.NativeGeodesicFlow

/-! Null sets on the physical frame quotient and their lifted sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.V5.Local.TupleIntegral
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

theorem frame_quotient (Γ : SurfaceGroup) : IsOpenQuotientMap (frameProjection Γ) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem project_deck (Γ : SurfaceGroup) (γ : Deck Γ) (x : PSL2) :
    frameProjection Γ (γ • x) = frameProjection Γ x :=
  Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨γ, rfl⟩)

theorem frame_saturation (Γ : SurfaceGroup) (K : Set PSL2) :
    frameProjection Γ ⁻¹' (frameProjection Γ '' K) = ⋃ γ : Deck Γ, γ • K := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (show x ∈ MulAction.orbit (Deck Γ) y from Quotient.exact he.symm)
    exact mem_iUnion.mpr ⟨γ, mem_smul_set.mpr ⟨y, hy, hγ⟩⟩
  intro h
  obtain ⟨γ, hg⟩ := mem_iUnion.mp h
  obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hg
  exact ⟨y, hy, (project_deck Γ γ y).symm⟩

theorem frame_measurable_image (Γ : SurfaceGroup) {K : Set PSL2} (hK : MeasurableSet K) :
    MeasurableSet (frameProjection Γ '' K) := by
  let := frameBundle_t2 Γ
  let := frameBundle_secondCountable Γ
  rw [← Measurable.measurableSet_preimage_iff_of_surjective
    (continuous_frameProjection Γ).measurable (frame_quotient Γ).surjective, frame_saturation]
  exact MeasurableSet.iUnion (fun g => hK.const_smul g)

theorem frame_projection_restrict (Γ : SurfaceGroup) {S : Set (FrameBundle Γ)}
    (hS : MeasurableSet S) :
    frameMeasure Γ S =
      modelFrameHaar (frameProjection Γ ⁻¹' S ∩ frameFundamentalSet Γ) := by
  rw [frameMeasure_eq_restricted_modelHaar, Measure.map_apply
    (continuous_frameProjection Γ).measurable hS,
    Measure.restrict_apply' (measurableSet_frameFundamentalSet Γ)]

private theorem frame_measure_image_le' (Γ : SurfaceGroup) {K : Set PSL2}
    (hK : MeasurableSet K) : frameMeasure Γ (frameProjection Γ '' K) ≤ modelFrameHaar K := by
  let FH := FrameHaar.fixedFrameHaarGeometry
  let : Measure.IsHaarMeasure modelFrameHaar := FH.haar
  let : SMulInvariantMeasure (Deck Γ) PSL2 modelFrameHaar :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩
  rw [frame_projection_restrict Γ (frame_measurable_image Γ hK), frame_saturation,
    iUnion_inter, (FH.fundamental Γ).measure_eq_tsum K]
  exact measure_iUnion_le _

theorem frame_measure_image_le (Γ : SurfaceGroup) (K : Set PSL2) :
    frameMeasure Γ (frameProjection Γ '' K) ≤ modelFrameHaar K :=
  (measure_mono (image_mono (subset_toMeasurable modelFrameHaar K))).trans
    ((frame_measure_image_le' Γ (measurableSet_toMeasurable _ _)).trans_eq (measure_toMeasurable _))

theorem frame_measure_image_compact_le (Γ : SurfaceGroup) {K : Set PSL2} (_hK : IsCompact K) :
    frameMeasure Γ (frameProjection Γ '' K) ≤ modelFrameHaar K :=
  frame_measure_image_le Γ K

theorem frame_null_iff (Γ : SurfaceGroup) {S : Set (FrameBundle Γ)} (hS : MeasurableSet S) :
    frameMeasure Γ S = 0 ↔ modelFrameHaar (frameProjection Γ ⁻¹' S) = 0 := by
  let FH := FrameHaar.fixedFrameHaarGeometry
  let : Measure.IsHaarMeasure modelFrameHaar := FH.haar
  let : SMulInvariantMeasure (Deck Γ) PSL2 modelFrameHaar :=
    ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩
  rw [frame_projection_restrict Γ hS]
  refine ⟨(FH.fundamental Γ).measure_zero_of_invariant _ ?_,
    measure_mono_null inter_subset_left⟩
  intro g
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage, project_deck]

theorem frame_all_null_iff (Γ : SurfaceGroup) {S : Set (FrameBundle Γ)} :
    frameMeasure Γ S = 0 ↔ modelFrameHaar (frameProjection Γ ⁻¹' S) = 0 := by
  constructor
  · intro h
    exact measure_mono_null (preimage_mono (subset_toMeasurable (frameMeasure Γ) S))
      ((frame_null_iff Γ (measurableSet_toMeasurable _ _)).mp
        ((measure_toMeasurable _).trans h))
  intro h
  have h₀ := frame_measure_image_le Γ (frameProjection Γ ⁻¹' S)
  rw [image_preimage_eq _ (frame_quotient Γ).surjective, h] at h₀
  exact le_antisymm h₀ bot_le

theorem frame_ae_iff (Γ : SurfaceGroup) {P : FrameBundle Γ → Prop} :
    (∀ᵐ q ∂frameMeasure Γ, P q) ↔ (∀ᵐ x ∂modelFrameHaar, P (frameProjection Γ x)) := by
  rw [ae_iff, ae_iff]
  exact frame_all_null_iff Γ

end WP.V5.Local.ConformalWitness.Hopf
