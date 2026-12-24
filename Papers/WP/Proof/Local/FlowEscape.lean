import Papers.WP.Proof.Local.FlowBoxes
import Papers.WP.Proof.Local.FlowProjectionNull

/-! Dense orbits for an ergodic flow and the obstruction from escape in both directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.V5.Local.TupleIntegral
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

attribute [local instance] frameHaar frameRightHaar

variable {Γ : SurfaceGroup}

private theorem visit_open (h : nativeGeodesicFlowErgodic Γ)
    {U : Set (FrameBundle Γ)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ q ∂frameMeasure Γ, ∃ t : ℝ, nativeGeodesicFlow Γ t q ∈ U := by
  let := nativeGeodesicFlowAction Γ
  let he : ErgodicSMul (Multiplicative ℝ) (FrameBundle Γ) (nativeLiouvilleMeasure Γ) := h
  let S := {q | ∃ t : ℝ, nativeGeodesicFlow Γ t q ∈ U}
  have hs : IsOpen S := by
    have ee : S = ⋃ t : ℝ, nativeGeodesicFlow Γ t ⁻¹' U := by
      ext q
      simp only [S, mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [ee]
    exact isOpen_iUnion fun t => hu.preimage
      ((native_geodesicFlow_continuous Γ).comp (continuous_const.prodMk continuous_id))
  have hi (g : Multiplicative ℝ) : (g • ·) ⁻¹' S = S := by
    ext q
    change (∃ t : ℝ, nativeGeodesicFlow Γ t (nativeGeodesicFlow Γ g.toAdd q) ∈ U) ↔
      ∃ t : ℝ, nativeGeodesicFlow Γ t q ∈ U
    simp only [← native_geodesicFlow_add]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, ht⟩
    rintro ⟨t, ht⟩
    exact ⟨t - g.toAdd, by rwa [add_sub_cancel]⟩
  have hh := he.aeconst_of_forall_preimage_smul_ae_eq hs.measurableSet
    (fun g => Filter.EventuallyEq.of_eq (hi g))
  have h₀ : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [nativeLiouvilleMeasure, Measure.ae_ennreal_smul_measure_eq h₀] at hh
  rcases eventuallyEmptyOrUniv_iff.mp hh with ha | ha
  · exact ha
  obtain ⟨q, hq⟩ := hne
  obtain ⟨x, rfl⟩ := (frame_quotient Γ).surjective q
  have hpos := (hs.preimage (continuous_frameProjection Γ)).measure_pos modelFrameHaar
    ⟨x, 0, by rwa [native_geodesicFlow_zero]⟩
  have hz : frameMeasure Γ S = 0 := by simpa only [ae_iff, not_not, ofPred_mem_eq] using ha
  exact (hpos.ne' ((frame_all_null_iff Γ).mp hz)).elim

theorem ae_dense_of_ergodic (h : nativeGeodesicFlowErgodic Γ) :
    ∀ᵐ x ∂modelFrameHaar,
      Dense (range fun t : ℝ => nativeGeodesicFlow Γ t (frameProjection Γ x)) := by
  let := frameBundle_secondCountable Γ
  apply (frame_ae_iff Γ (P := fun q => Dense (range fun t : ℝ => nativeGeodesicFlow Γ t q))).mp
  have hb := TopologicalSpace.isBasis_countableBasis (FrameBundle Γ)
  have hh : ∀ᵐ q ∂frameMeasure Γ, ∀ U ∈ TopologicalSpace.countableBasis (FrameBundle Γ),
      ∃ t : ℝ, nativeGeodesicFlow Γ t q ∈ U :=
    (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).mpr
      (fun _ hu => visit_open h (hb.isOpen hu) (TopologicalSpace.nonempty_of_mem_countableBasis hu))
  filter_upwards [hh] with q hq
  rw [dense_iff_inter_open]
  rintro U hu ⟨p, hp⟩
  obtain ⟨V, hv, _, hsub⟩ := hb.exists_subset_of_mem_open hp hu
  obtain ⟨t, ht⟩ := hq V hv
  exact ⟨_, hsub ht, t, rfl⟩

private def Escapes (Γ : SurfaceGroup) : Prop :=
  ∀ K : Set PSL2, IsCompact K → ∀ᵐ x ∂modelFrameHaar, ∀ᶠ n : ℕ in atTop,
    ∀ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∉ K

private theorem forward_escape (h : Escapes Γ) {K : Set PSL2} (hK : IsCompact K) :
    ∀ᵐ x ∂modelFrameHaar, ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, R ≤ t →
      ∀ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion t ∉ K := by
  let K' := K * (motion '' Icc (-1 : ℝ) 0)
  have hk : IsCompact K' := hK.mul (isCompact_Icc.image continuous_motion)
  filter_upwards [h K' hk] with x hx
  obtain ⟨N, hn⟩ := eventually_atTop.mp hx
  refine ⟨N, Nat.cast_nonneg _, fun t ht γ hg => ?_⟩
  have ht' : 0 ≤ t := (Nat.cast_nonneg _).trans ht
  apply hn ⌊t⌋₊ (Nat.le_floor ht) γ
  have hn' : (⌊t⌋₊ : ℝ) - t ∈ Icc (-1 : ℝ) 0 :=
    ⟨by linarith [Nat.lt_floor_add_one t], sub_nonpos.mpr (Nat.floor_le ht')⟩
  refine mem_mul.mpr ⟨_, hg, _, ⟨_, hn', rfl⟩, ?_⟩
  rw [mul_assoc, ← motion_add, add_sub_cancel]

private theorem lifted (Γ : SurfaceGroup) {K : Set PSL2} {x : PSL2} {t : ℝ}
    (ht : nativeGeodesicFlow Γ t (frameProjection Γ x) ∈ frameProjection Γ '' K) :
    ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion t ∈ K := by
  have hw : x * motion t ∈ frameProjection Γ ⁻¹' (frameProjection Γ '' K) := ht
  rw [frame_saturation] at hw
  obtain ⟨γ, hγ⟩ := mem_iUnion.mp hw
  have h₀ := mem_smul_set_iff_inv_smul_mem.mp hγ
  exact ⟨γ, by rw [mul_assoc]; exact h₀⟩

private theorem both_escape (h : Escapes Γ) {K : Set PSL2} (hK : IsCompact K) :
    ∀ᵐ x ∂modelFrameHaar, ∃ R : ℝ, ∀ t : ℝ,
      nativeGeodesicFlow Γ t (frameProjection Γ x) ∈ frameProjection Γ '' K →
        t ∈ Icc (-R) R := by
  have hπ := (measurePreserving_mul_right modelFrameHaar turn).quasiMeasurePreserving
  have hh := (hK.image (continuous_id.mul continuous_const) :
    IsCompact ((fun x => x * turn) '' K))
  filter_upwards [forward_escape h hK, hπ.ae (forward_escape h hh)] with x hx hx'
  obtain ⟨R, _, hr⟩ := hx
  obtain ⟨S, _, hs⟩ := hx'
  refine ⟨max R S, fun t ht => ?_⟩
  obtain ⟨γ, hg⟩ := lifted Γ ht
  have hl : t < R := lt_of_not_ge fun hh => hr t hh γ hg
  have hu : -t < S := by
    by_contra! hh
    apply hs (-t) hh γ
    refine ⟨_, hg, ?_⟩
    simp only [mul_assoc, turn_motion, neg_neg]
  exact ⟨neg_le.mp (hu.le.trans (le_max_right _ _)), hl.le.trans (le_max_left _ _)⟩

private theorem real_coordinate (r t : ℝ) :
    ((up r * motion t) • axis 0).re = r := by
  rw [mul_smul, motion, WP.V5.RootedHolonomy.psl_mk_smul, diagonal_axis, up,
    WP.V5.RootedHolonomy.psl_mk_smul, AxisClassification.unipotent_smul,
    UpperHalfPlane.vadd_re]
  simp [axis]

/-- Each lifted orbit meets the horizontal horocycle in at most one point
per deck element. This also applies to noncompact surfaces. -/
theorem orbit_horocycle_countable (Γ : SurfaceGroup) (x : PSL2) :
    {r : ℝ | ∃ t : ℝ, nativeGeodesicFlow Γ t (frameProjection Γ x) =
      frameProjection Γ (up r)}.Countable := by
  let f (γ : Deck Γ) := (((γ : PSL2) * x) • axis 0).re
  refine (countable_range f).mono ?_
  rintro r ⟨t, ht⟩
  obtain ⟨γ, hg⟩ := MulAction.mem_orbit_iff.mp
    (show up r ∈ MulAction.orbit (Deck Γ) (x * motion t) from Quotient.exact ht.symm)
  change (γ : PSL2) * (x * motion t) = up r at hg
  have he : (γ : PSL2) * x = up r * motion (-t) := by
    rw [← hg, mul_assoc, mul_assoc, ← motion_add, add_neg_cancel, motion_zero, mul_one]
  refine ⟨γ, ?_⟩
  unfold f
  rw [he, real_coordinate]

private theorem dense_within {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : ℝ → X} {V : Set X} {R : ℝ} (h : Dense (range F)) (hf : Continuous F)
    (hv : IsOpen V) (hb : ∀ t, F t ∈ V → t ∈ Icc (-R) R) : V ⊆ F '' Icc (-R) R := by
  intro q hq
  by_contra hn
  have hc : IsClosed (F '' Icc (-R) R) := (isCompact_Icc.image hf).isClosed
  obtain ⟨p, ⟨hp, hp'⟩, t, rfl⟩ := h.inter_open_nonempty _ (hv.inter hc.isOpen_compl) ⟨q, hq, hn⟩
  exact hp' ⟨t, hb t hp, rfl⟩

private theorem horizontal_obstruction (Γ : SurfaceGroup) (x : PSL2) {K : Set PSL2}
    (hk : K ∈ 𝓝 (1 : PSL2))
    (h : ∀ r : ℝ, up r ∈ interior K → ∃ t : ℝ, nativeGeodesicFlow Γ t (frameProjection Γ x) =
      frameProjection Γ (up r)) : False := by
  have ho : IsOpen (up ⁻¹' interior K) := isOpen_interior.preimage continuous_up
  have hne : (up ⁻¹' interior K).Nonempty :=
    ⟨0, by rw [mem_preimage, up_zero]; exact mem_interior_iff_mem_nhds.mpr hk⟩
  exact (ho.measure_pos volume hne).ne' (measure_mono_null (fun r hr => h r hr)
    ((orbit_horocycle_countable Γ x).measure_zero volume))

private theorem time_continuous (Γ : SurfaceGroup) (q : FrameBundle Γ) :
    Continuous (fun t : ℝ => nativeGeodesicFlow Γ t q) := by
  have h₀ : Continuous (fun t : ℝ => (t, q)) := continuous_id.prodMk continuous_const
  have hf := (native_geodesicFlow_continuous Γ).comp h₀
  simp only [Function.comp_def] at hf
  exact hf

private theorem dense_not_bounded (Γ : SurfaceGroup) (x : PSL2)
    (h : Dense (range fun t : ℝ => nativeGeodesicFlow Γ t (frameProjection Γ x)))
    {K : Set PSL2} (hk : K ∈ 𝓝 (1 : PSL2)) {R : ℝ}
    (hb : ∀ t : ℝ, nativeGeodesicFlow Γ t (frameProjection Γ x) ∈ frameProjection Γ '' K →
      t ∈ Icc (-R) R) : False := by
  let := frameBundle_t2 Γ
  let F := fun t : ℝ => nativeGeodesicFlow Γ t (frameProjection Γ x)
  let V := frameProjection Γ '' interior K
  have hv : IsOpen V := (frame_quotient Γ).isOpenMap (interior K) isOpen_interior
  have hf : Continuous F := time_continuous Γ (frameProjection Γ x)
  have hs : V ⊆ F '' Icc (-R) R :=
    dense_within (F := F) (R := R) h hf hv
      (fun t ht => hb t (image_mono (f := frameProjection Γ) (interior_subset (s := K)) ht))
  apply horizontal_obstruction Γ x hk
  intro r hr
  obtain ⟨t, _, ht⟩ := hs (show frameProjection Γ (up r) ∈ V from ⟨up r, hr, rfl⟩)
  exact ⟨t, ht⟩

/-- Escape at positive integer times, on every compact window of the
universal cover, precludes ergodicity of the full geodesic flow. -/
theorem not_ergodic_of_escape (Γ : SurfaceGroup)
    (h : ∀ K : Set PSL2, IsCompact K → ∀ᵐ x ∂modelFrameHaar, ∀ᶠ n : ℕ in atTop,
      ∀ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∉ K) :
    ¬nativeGeodesicFlowErgodic Γ := by
  intro he
  obtain ⟨K, hk, hh⟩ := exists_compact_mem_nhds (1 : PSL2)
  obtain ⟨x, hd, R, hr⟩ := ((ae_dense_of_ergodic he).and (both_escape h hk)).exists
  exact dense_not_bounded Γ x hd hh hr

end WP.V5.Local.ConformalWitness.Hopf
