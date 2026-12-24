import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorArea

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The very same ambient quotient map is genuinely a local isometry, including at every
interior point. No area or compactness premise on the whole intrinsic orbit is used. -/
theorem ambientMap_local_isometry (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (p : OrbitSurface (pieceGroup Δ F z)) :
    ∃ r > 0, Isometry (fun q : ball p r => ambientMap Δ F z q.val) := by
  let Γ := pieceGroup Δ F z
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨a, ha, hiΔ⟩ := OrbitSurface.exists_ball_projection_isometry Δ x
  obtain ⟨b, hb, hiΓ⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  let r := min a b
  refine ⟨r, lt_min ha hb, Isometry.of_dist_eq ?_⟩
  rintro ⟨q, hq⟩ ⟨s, hs⟩
  obtain ⟨u, hu, heu⟩ := (OrbitSurface.image_ball_projection Γ x r).symm ▸ hq
  obtain ⟨v, hv, hev⟩ := (OrbitSurface.image_ball_projection Γ x r).symm ▸ hs
  change dist (ambientMap Δ F z q) (ambientMap Δ F z s) = dist q s
  rw [← heu, ← hev, ambientMap_project, ambientMap_project]
  exact (hiΔ.dist_eq ⟨u, ball_subset_ball (min_le_left a b) hu⟩
    ⟨v, ball_subset_ball (min_le_left a b) hv⟩).trans
    (hiΓ.dist_eq ⟨u, ball_subset_ball (min_le_right a b) hu⟩
      ⟨v, ball_subset_ball (min_le_right a b) hv⟩).symm

lemma componentOrbitImage_eq_domain_interior (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    componentOrbitImage Δ F z = interior (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)) := by
  ext p
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective (pieceGroup Δ F z) p
  change x ∈ OrbitSurface.projection (pieceGroup Δ F z) ⁻¹' componentOrbitImage Δ F z ↔
    x ∈ OrbitSurface.projection (pieceGroup Δ F z) ⁻¹'
      interior (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))
  rw [preimage_componentOrbitImage, preimage_interior _ _ (pieceDomain_invariant Δ F z),
    pieceDomain_interior_eq_component Δ F z hz]

/-- The actual orbit-domain frontier has zero area, before any finite-area conclusion. -/
lemma imageDomain_frontier_area_zero (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    OrbitSurface.area (pieceGroup Δ F z)
      (frontier (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))) = 0 := by
  rw [OrbitSurface.area_apply _ isClosed_frontier.measurableSet,
    preimage_frontier _ _ (pieceDomain_invariant Δ F z)]
  exact measure_mono_null inter_subset_left (pieceDomain_frontier_volume_zero Δ F z hz)

/-- Closing upstairs adds only the true null physical boundary, not an ambient component closure. -/
theorem pieceDomain_area_eq_interior (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    OrbitSurface.area (pieceGroup Δ F z) (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)) =
      OrbitSurface.area (pieceGroup Δ F z) (componentOrbitImage Δ F z) := by
  have hn := imageDomain_frontier_area_zero Δ F z hz
  have hh := measure_sdiff_null'
    (s₁ := imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))
    (measure_mono_null inter_subset_right hn)
  rw [self_sdiff_frontier] at hh
  rw [componentOrbitImage_eq_domain_interior Δ F z hz]
  exact hh.symm

/-- Actual canonical area of this intrinsic closed piece is bounded by the original ambient area. -/
theorem pieceDomain_area_le_ambient (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    OrbitSurface.area (pieceGroup Δ F z) (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)) ≤
      OrbitSurface.area Δ univ := by
  rw [pieceDomain_area_eq_interior Δ F z hz]
  exact interior_area_le_ambient Δ F z

theorem canonicalArea_le_ambient (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    canonicalArea (pieceGroup Δ F z) (pieceDomain Δ F z) univ ≤ OrbitSurface.area Δ univ := by
  rw [canonicalArea_univ _ _ (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)]
  exact pieceDomain_area_le_ambient Δ F z hz

/-- Only the original ambient finite-area premise is needed.
Finite area of the whole intrinsic orbit surface is never asserted. -/
theorem pieceDomain_finite_area (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    OrbitSurface.area (pieceGroup Δ F z) (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)) ≠ ⊤ :=
  (lt_of_le_of_lt (pieceDomain_area_le_ambient Δ F z hz) (lt_top_iff_ne_top.mpr hf)).ne

end WP.Geometry.HyperbolicModel.FiniteCut
