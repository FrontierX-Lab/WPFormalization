import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.NativeMetric
import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.ProjectedCircles

/-! True arclength parametrization of the original Klein chord, with exact
point image and original endpoint distance. The old parameter is not affine
arclength and is never asserted to be1-Lipschitz. -/

noncomputable section

open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ShortNetwork

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

theorem segment_injective {a : PSL2} (hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I) :
    Function.Injective (segment a) := by
  intro s t he
  apply Subtype.val_injective
  have hk : klein UpperHalfPlane.I ≠ klein (a • UpperHalfPlane.I) :=
    fun h => hne (klein_injective h)
  apply (AffineMap.lineMap_injective ℝ hk)
  have h := congrArg klein he
  simpa only [BasedLoops.segment, klein_kleinSegment, AffineMap.lineMap_apply_module] using h

theorem selfFibers_mover (Gamma : SurfaceGroup) {a : PSL2}
    (hf : parameterFibers Gamma selfAllowed a a) : UpperHalfPlane.I ≠ a • UpperHalfPlane.I := by
  intro he
  have hc (t : unitInterval) : segment a t = UpperHalfPlane.I := by
    unfold BasedLoops.segment
    rw [← he, kleinSegment_same]
  let mid : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp : projectedSegment Gamma a 0 = projectedSegment Gamma a mid := by
    simp only [projectedSegment, hc]
  have h := hf 0 mid hp
  rcases h with h | h | h
  · have hn := congrArg (fun x : unitInterval => (x : ℝ)) h
    norm_num [mid] at hn
  · have hn := congrArg (fun x : unitInterval × unitInterval => (x.2 : ℝ)) h
    norm_num [mid] at hn
  · have hn := congrArg (fun x : unitInterval × unitInterval => (x.1 : ℝ)) h
    norm_num at hn

/-- Exact interval image, not just containment in some unrelated line. -/
theorem exists_line_interval {a : PSL2} (hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I) :
    ∃ gamma : ℝ → ℍ, ∃ x y : ℝ, Isometry gamma ∧ gamma x = UpperHalfPlane.I ∧
      gamma y = a • UpperHalfPlane.I ∧ gamma '' uIcc x y = range (segment a) := by
  obtain ⟨gamma, hg, _, _, hpath⟩ := segment_isometric_line a
  let e := hg.isometryEquivOnRange
  let k (t : unitInterval) : range gamma := ⟨segment a t, hpath t⟩
  have hk : Continuous k :=
    (continuous_segment.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let f : unitInterval → ℝ := fun t => e.symm (k t)
  have hc : Continuous f := e.symm.continuous.comp hk
  have he (t : unitInterval) : gamma (f t) = segment a t :=
    congrArg Subtype.val (e.apply_symm_apply (k t))
  have hi : Function.Injective f := by
    intro s t h
    apply segment_injective hne
    exact (he s).symm.trans ((congrArg gamma h).trans (he t))
  refine ⟨gamma, f 0, f 1, hg, (he 0).trans (segment_zero a),
    (he 1).trans (segment_one a), ?_⟩
  apply subset_antisymm
  · rintro z ⟨u, hu, rfl⟩
    have hm : u ∈ range f := (isPreconnected_range hc).ordConnected.uIcc_subset
      (mem_range_self 0) (mem_range_self 1) hu
    obtain ⟨t, rfl⟩ := hm
    exact ⟨t, (he t).symm⟩
  · rintro z ⟨t, rfl⟩
    refine ⟨f t, ?_, he t⟩
    rcases hc.strictMono_of_inj_boundedOrder' hi with hm | hm
    · rw [uIcc_of_le (hm.monotone (show (0 : unitInterval) ≤ 1 from bot_le))]
      exact ⟨hm.monotone bot_le, hm.monotone le_top⟩
    · rw [uIcc_of_ge (hm.antitone (show (0 : unitInterval) ≤ 1 from bot_le))]
      exact ⟨hm.antitone le_top, hm.antitone bot_le⟩

/-- A true unit-speed real line and positive interval realize EXACTLY the
original actual chord. Length is original hyperbolic endpoint distance. -/
theorem exists_unit_chord {a : PSL2} (hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I) :
    ∃ c : ℝ → ℍ, ∃ ell : ℝ, Isometry c ∧ c 0 = UpperHalfPlane.I ∧
      c ell = a • UpperHalfPlane.I ∧ 0 < ell ∧
      ell = dist UpperHalfPlane.I (a • UpperHalfPlane.I) ∧
      c '' Icc 0 ell = range (segment a) := by
  obtain ⟨gamma, x, y, hg, hx, hy, hR⟩ := exists_line_interval hne
  have hxy : x ≠ y := fun h => hne (hx.symm.trans ((congrArg gamma h).trans hy))
  by_cases hle : x ≤ y
  · let c : ℝ → ℍ := fun t => gamma (x + t)
    have hc : Isometry c := hg.comp (isometry_add_left x)
    have hl : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne hle hxy)
    refine ⟨c, y - x, hc, ?_, ?_, hl, ?_, ?_⟩
    · simpa only [c, add_zero] using hx
    · have h : x + (y - x) = y := by ring
      simpa only [c, h] using hy
    · rw [← congrArg₂ dist hx hy, hg.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · apply subset_antisymm
      · rintro z ⟨t, ht, rfl⟩
        apply hR.subset
        refine ⟨x + t, ?_, rfl⟩
        rw [uIcc_of_le hle]
        constructor <;> linarith [ht.1, ht.2]
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := hR.symm.subset hz
        rw [uIcc_of_le hle] at hu
        refine ⟨u - x, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        dsimp only [c]
        congr 1
        ring
  · have hle' : y ≤ x := (lt_of_not_ge hle).le
    let c : ℝ → ℍ := fun t => gamma (x - t)
    have hc : Isometry c := by
      simpa only [c, Function.comp_def, sub_eq_add_neg] using
        hg.comp ((isometry_add_left x).comp (isometry_neg : Isometry (fun t : ℝ => -t)))
    have hl : 0 < x - y := sub_pos.mpr (lt_of_not_ge hle)
    refine ⟨c, x - y, hc, ?_, ?_, hl, ?_, ?_⟩
    · simpa only [c, sub_zero] using hx
    · have h : x - (x - y) = y := by ring
      simpa only [c, h] using hy
    · rw [← congrArg₂ dist hx hy, hg.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle')]
    · apply subset_antisymm
      · rintro z ⟨t, ht, rfl⟩
        apply hR.subset
        refine ⟨x - t, ?_, rfl⟩
        rw [uIcc_of_ge hle']
        constructor <;> linarith [ht.1, ht.2]
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := hR.symm.subset hz
        rw [uIcc_of_ge hle'] at hu
        refine ⟨x - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        dsimp only [c]
        congr 1
        ring

end WP.V5.Local.ConformalWitness.ShortNetwork
