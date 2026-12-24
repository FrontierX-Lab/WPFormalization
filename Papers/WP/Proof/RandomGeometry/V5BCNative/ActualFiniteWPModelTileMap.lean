import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPTriangleBoundaryFamily
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPConvexBoundaryExtension

/-! Extend three prescribed actual arclength side shifts to one model ideal triangle. -/

noncomputable section

open Set Metric Filter
open scoped UpperHalfPlane Topology
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.Geometry.ActualFiniteWPRadiusBoundaryExtension

local notation "Hull" => actualFiniteWPStandardKleinHull

private theorem triangleRegion_eq_model_klein_preimage : triangleRegion = klein ⁻¹' Hull := by
  rw [actualFiniteWPStandardKleinHull,actual_finite_wp_standard_klein_corners,
    triangleRegion_eq_klein_preimage_hull]

private def modelKleinDomain : Set ℂ := Hull ∩ ball (0 : ℂ) 1

private def actualModelTriangleKlein : Triangle ≃ₜ modelKleinDomain where
  toFun q := ⟨klein q.val,⟨by
      change q.val ∈ klein ⁻¹' Hull
      rw [←triangleRegion_eq_model_klein_preimage]
      exact q.property,
    (kleinHomeomorph q.val).property⟩⟩
  invFun z := ⟨kleinHomeomorph.symm ⟨z.val,z.property.2⟩, by
    change kleinHomeomorph.symm ⟨z.val,z.property.2⟩ ∈ triangleRegion
    rw [triangleRegion_eq_model_klein_preimage]
    change klein (kleinHomeomorph.symm ⟨z.val,z.property.2⟩) ∈ Hull
    rw [show klein (kleinHomeomorph.symm ⟨z.val,z.property.2⟩) = z.val from
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨z.val,z.property.2⟩)]
    exact z.property.1⟩
  left_inv q := Subtype.ext (kleinHomeomorph.symm_apply_apply q.val)
  right_inv z := by
    apply Subtype.ext
    change klein (kleinHomeomorph.symm ⟨z.val,z.property.2⟩) = z.val
    exact congrArg (fun w : ball (0 : ℂ) 1 => w.val)
      (kleinHomeomorph.apply_symm_apply ⟨z.val,z.property.2⟩)
  continuous_toFun := ((continuous_subtype_val.comp kleinHomeomorph.continuous).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z : modelKleinDomain => kleinHomeomorph.symm ⟨z.val,z.property.2⟩)
    exact kleinHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)

private theorem hull_frontier_of_norm_one {q : ℂ} (hq : q ∈ Hull) (hn : ‖q‖ = 1) :
    q ∈ frontier Hull := by
  rw [frontier,actual_finite_wp_standard_klein_hull_closed.closure_eq]
  refine ⟨hq, fun h => ?_⟩
  have hb := interior_mono actual_finite_wp_standard_klein_hull_disk h
  rw [interior_closedBall',mem_ball_zero_iff,hn] at hb
  exact (lt_irrefl 1) hb

/-- The resulting native ideal-tile map has the exact translated side coordinates
and equals the identity in a neighborhood of an actual finite interior point. -/
theorem exists_actual_finite_wp_model_tile_map (d : Fin 3 → ℝ) :
    ∃ h : Triangle ≃ₜ Triangle,
      (∀ j s, h (triangleSide j s) = triangleSide j (s + d j)) ∧
      ∃ p ∈ interior triangleRegion, ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ triangleRegion,
        (h ⟨z,hz⟩ : ℍ) = z := by
  have hBound : Bornology.IsBounded Hull := isBounded_closedBall.subset
    actual_finite_wp_standard_klein_hull_disk
  obtain ⟨F,hHull,hFront,p,hp,hGerm⟩ := exists_convex_tile_boundary_extension
    actual_finite_wp_standard_klein_hull_closed (convex_convexHull ℝ _)
    actual_finite_wp_standard_klein_hull_interior_nonempty hBound
    (actualFiniteWPTriangleBoundaryFamily d)
    (continuous_actual_finite_wp_triangle_boundary_family d)
    (continuous_actual_finite_wp_triangle_boundary_family_inv d)
    (actual_finite_wp_triangle_boundary_family_zero d)
  have hHullMem (z : ℂ) : z ∈ Hull ↔ F z ∈ Hull := by
    exact ⟨fun hz => hHull ▸ mem_image_of_mem F hz,
      fun hz => by
        obtain ⟨w,hw,he⟩ := (hHull.symm ▸ hz : F z ∈ F '' Hull)
        exact F.injective he ▸ hw⟩
  have hFix (z : ℂ) (hz : z ∈ Hull) (hn : ‖z‖ = 1) : F z = z :=
    (hFront ⟨z,hull_frontier_of_norm_one hz hn⟩).trans
      (actual_finite_wp_triangle_boundary_family_fixes_ideal d 1 _ hn)
  have hMem (z : ℂ) : z ∈ modelKleinDomain ↔ F z ∈ modelKleinDomain := by
    constructor
    · rintro ⟨hz,hB⟩
      have hZ := (hHullMem z).mp hz
      refine ⟨hZ,mem_ball_zero_iff.mpr ?_⟩
      have hn := mem_closedBall_zero_iff.mp (actual_finite_wp_standard_klein_hull_disk hZ)
      refine lt_of_le_of_ne hn fun he => ?_
      have heq := F.injective (hFix _ hZ he)
      exact (mem_ball_zero_iff.mp hB).ne (heq ▸ he)
    · rintro ⟨hZ,hB⟩
      have hz := (hHullMem z).mpr hZ
      refine ⟨hz,mem_ball_zero_iff.mpr ?_⟩
      have hn := mem_closedBall_zero_iff.mp (actual_finite_wp_standard_klein_hull_disk hz)
      refine lt_of_le_of_ne hn fun he => ?_
      exact (mem_ball_zero_iff.mp hB).ne (by rw [hFix _ hz he,he])
  let F₀ := F.subtype hMem
  let h := actualModelTriangleKlein.trans (F₀.trans actualModelTriangleKlein.symm)
  have hK (q : Triangle) : klein (h q).val = F (klein q.val) := by
    let w := F₀ (actualModelTriangleKlein q)
    have he := actualModelTriangleKlein.apply_symm_apply w
    calc
      klein (h q).val = (actualModelTriangleKlein (actualModelTriangleKlein.symm w)).val := rfl
      _ = w.val := congrArg (fun z : modelKleinDomain => z.val) he
      _ = F (klein q.val) := rfl
  refine ⟨h,?_ ,?_⟩
  · intro j s
    apply Subtype.ext
    apply klein_injective
    rw [hK]
    have hs := actual_finite_wp_klein_side_point_mem j s
    have hb : klein (sidePoint j s) ∈ frontier Hull := by
      rw [actual_finite_wp_standard_klein_frontier]
      exact mem_iUnion.mpr ⟨j,hs⟩
    rw [show (triangleSide j s).val = sidePoint j s by rfl,hFront ⟨_,hb⟩,
      actual_finite_wp_triangle_boundary_family_on_side d 1 _ j hs,one_mul,
      actual_finite_wp_klein_side_translation_readout]
    rfl
  · have hpB : p ∈ ball (0 : ℂ) 1 := by
      have hB := interior_mono actual_finite_wp_standard_klein_hull_disk hp
      rwa [interior_closedBall'] at hB
    let q : ℍ := kleinHomeomorph.symm ⟨p,hpB⟩
    have hq : klein q = p := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨p,hpB⟩)
    have hCont : Continuous klein := continuous_subtype_val.comp kleinHomeomorph.continuous
    have hqInt : q ∈ interior triangleRegion := by
      apply interior_maximal (t := klein ⁻¹' interior Hull) _ (isOpen_interior.preimage hCont)
      · change klein q ∈ interior Hull
        rwa [hq]
      · rw [triangleRegion_eq_model_klein_preimage]
        exact preimage_mono interior_subset
    refine ⟨q,hqInt,?_⟩
    have hNear := hGerm.comp_tendsto (by rw [← hq]; exact hCont.continuousAt)
    filter_upwards [hNear] with z hz hZ
    apply klein_injective
    rw [hK]
    exact hz

end WP.V5.Brownian.BC
