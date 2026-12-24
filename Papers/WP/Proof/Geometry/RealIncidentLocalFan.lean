import Papers.WP.Proof.Geometry.RealIncidentVertexGeometry
import Papers.WP.Proof.Geometry.RestrictedIncidentUnitLinkChains

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.CircularSectors WP.Geometry.CornerCones
open WP.Geometry.EuclideanConvexFan WP.Geometry.CenterFans Axial

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f))
include hcompact

/-- Common REAL Klein fan chart at one given ACTUAL H vertex. -/
theorem exists_real_incident_common_chart_radius (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ball (klein z) ε ⊆ ball (0 : ℂ) 1 ∧
      (∀ γ : incidentTiles Γ o z.val, ∀ x ∈ ball (klein z) ε,
        x ∈ klein '' ((γ : Γ) • fundamentalDomain Γ C o) ↔
          x - klein z ∈ positiveCone
            (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
            (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2) ∧
      klein '' C ∩ ball (klein z) ε = ⋃ γ : incidentTiles Γ o z.val,
        ball (klein z) ε ∩ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
  let radius := fun γ : incidentTiles Γ o z.val =>
    (exists_real_incident_corner_radius Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz
      γ).choose
  have hpos (γ : incidentTiles Γ o z.val) : 0 < radius γ :=
    (exists_real_incident_corner_radius Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz γ)
      |>.choose_spec.1
  obtain ⟨a, ha, hstar⟩ := exists_incident_tile_radius Γ o z.val
  let U : Set ℍ := ball z.val a ∩ ⋂ γ : incidentTiles Γ o z.val, ball z.val (radius γ)
  have hU : IsOpen U := isOpen_ball.inter (isOpen_iInter_of_finite fun _ => isOpen_ball)
  have hzU : z.val ∈ U := ⟨mem_ball_self ha, mem_iInter.mpr fun γ => mem_ball_self (hpos γ)⟩
  have hK : IsOpenMap klein :=
    isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp
    ((hK U hU).mem_nhds ⟨z.val, hzU, rfl⟩)
  have hdisk : ball (klein z) ε ⊆ ball (0 : ℂ) 1 := by
    rintro x hx
    obtain ⟨w, _, rfl⟩ := hsmall hx
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one w
  refine ⟨ε, hε, hdisk, ?_, ?_⟩
  · intro γ x hx
    obtain ⟨w, hw, hwx⟩ := hsmall hx
    have himg : x ∈ klein '' ((γ : Γ) • fundamentalDomain Γ C o) ↔
        w ∈ (γ : Γ) • fundamentalDomain Γ C o := by
      constructor
      · rintro ⟨y, hy, he⟩
        exact klein_injective (he.trans hwx.symm) ▸ hy
      · intro hy
        exact ⟨w, hy, hwx⟩
    have haction : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))⁻¹ x =
        klein ((γ : Γ)⁻¹ • w) := by
      rw [← hwx, ← map_inv, kleinAction_klein]
      rfl
    have hlink := real_incident_pullback_cone_iff Γ C o hInv f hcenter hclosure hpoint hsub
      z hz γ x (by simpa using (ball_subset_closedBall (hdisk hx)))
    rw [haction] at hlink
    exact himg.trans (((exists_real_incident_corner_radius Γ C o hInv f hcenter hclosure hpoint
      hsub hcompact z hz γ).choose_spec.2 w (mem_iInter.mp hw.2 γ)).trans hlink)
  · ext x
    constructor
    · rintro ⟨⟨w, hwC, hwx⟩, hx⟩
      obtain ⟨v, hv, hvx⟩ := hsmall hx
      have hwv : w = v := klein_injective (hwx.trans hvx.symm)
      obtain ⟨γ, hγ⟩ := exists_mem_translate_dirichletCell Γ o w
      have hi : γ ∈ incidentTiles Γ o z.val :=
        (hstar γ).mp ⟨w, hwv ▸ hv.1, hγ⟩
      exact mem_iUnion.mpr ⟨⟨γ, hi⟩, hx, w,
        by rw [restrictedTile_eq Γ C o hInv]; exact ⟨hwC, hγ⟩, hwx⟩
    · intro hx
      obtain ⟨γ, hb, w, hw, hwx⟩ := mem_iUnion.mp hx
      exact ⟨⟨w, (restrictedTile_eq Γ C o hInv γ ▸ hw).1, hwx⟩, hb⟩

/-- The actual cones cover the full tangent plane at each genuine interior vertex. -/
theorem realIncidentCones_cover_of_interior (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (hzi : z.val ∈ interior C) :
    (⋃ γ : incidentTiles Γ o z.val, positiveCone
      (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
      (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2) = univ := by
  obtain ⟨ε, hε, _, hgerms, hcover⟩ :=
    exists_real_incident_common_chart_radius Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz
  have hzI : klein z ∈ interior (klein '' C) := by
    change z.val ∈ klein ⁻¹' interior (klein '' C)
    rwa [preimage_interior_klein_image]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.inter isOpen_interior).mem_nhds ⟨mem_ball_self hε, hzI⟩)
  ext v
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction (klein z) v δ hδ
    have hm : klein z + t • v ∈ ⋃ γ : incidentTiles Γ o z.val,
        ball (klein z) ε ∩ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
      rw [← hcover]
      exact ⟨interior_subset (hball hx).2, (hball hx).1⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hm
    have hs := (hgerms γ _ hγ.1).mp hγ.2
    rw [add_sub_cancel_left] at hs
    exact mem_iUnion.mpr ⟨γ, (positive_smul_mem_cone_iff _ _ v t ht).mp hs⟩


omit hcompact in
/-- A genuine closed unit-link piece at the given actual H vertex; neighboring
closed-disk vertices may be ideal and are never given fictitious H lifts. -/
def realIncidentUnitLink (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) : Set ℂ :=
  sphere 0 1 ∩ positiveCone
    (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
    (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2

include hc in
lemma realIncidentCones_halfplane (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (hzb : z.val ∈ frontier C) :
    ∃ L : ℂ →L[ℝ] ℝ, L (klein o - klein z) < 0 ∧
      (⋃ γ : incidentTiles Γ o z.val, positiveCone
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2) =
          {v | L v ≤ 0} := by
  obtain ⟨P, r, hr, _, _, hfc, hfz, _, hgerm⟩ :=
    exists_actual_boundary_halfplane_germ C o hc hconv ho hgeo z.val hzb
  let F := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  let rays := realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz
  obtain ⟨ε, hε, _, hcones, hcover⟩ :=
    exists_real_incident_common_chart_radius Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz
  have hFz : F (klein z) = 0 := hfz
  have hval (t : ℝ) (v : ℂ) : F (klein z + t • v) = t * F.contLinear v := by
    simpa only [vadd_eq_add, map_smul, smul_eq_mul, hFz, zero_add, add_comm] using
      F.map_vadd (klein z) (t • v)
  refine ⟨F.contLinear, ?_, ?_⟩
  · have he : F.contLinear (klein o - klein z) = F (klein o) - F (klein z) :=
      F.contLinear_map_vsub _ _
    rw [he, hFz, sub_zero]
    exact hfc
  · ext v
    obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction (klein z) v
      (min r ε) (lt_min hr hε)
    have hxr := ball_subset_ball (min_le_left r ε) hx
    have hxε := ball_subset_ball (min_le_right r ε) hx
    constructor
    · intro hv
      obtain ⟨γ, hγ⟩ := mem_iUnion.mp hv
      have hm : klein z + t • v ∈ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
        apply (hcones γ _ hxε).mpr
        rw [add_sub_cancel_left]
        exact (positive_smul_mem_cone_iff _ _ v t ht).mpr hγ
      have hC : klein z + t • v ∈ klein '' C := by
        obtain ⟨w, hw, he⟩ := hm
        exact ⟨w, (restrictedTile_eq Γ C o hInv γ ▸ hw).1, he⟩
      have hs := (hgerm _ hxr).mp hC
      rw [hval] at hs
      exact nonpos_of_mul_nonpos_right hs ht
    · intro hv
      have hs : F (klein z + t • v) ≤ 0 := by
        rw [hval]
        exact mul_nonpos_of_nonneg_of_nonpos ht.le hv
      have hC := (hgerm _ hxr).mpr hs
      have hmem : klein z + t • v ∈ ⋃ γ : incidentTiles Γ o z.val,
          ball (klein z) ε ∩ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
        rw [← hcover]
        exact ⟨hC, hxε⟩
      obtain ⟨γ, hb, hm⟩ := mem_iUnion.mp hmem
      have hs := (hcones γ _ hb).mp hm
      rw [add_sub_cancel_left] at hs
      exact mem_iUnion.mpr ⟨γ, (positive_smul_mem_cone_iff _ _ v t ht).mp hs⟩

lemma realIncidentUnitLink_nonempty (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    (realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).Nonempty := by
  let a := (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
  let b := (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2
  have hab : 0 < cross a b :=
    realIncidentRays_cross_pos Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz γ
  have ha : a ≠ 0 := by intro he; simp only [he, cross, Complex.zero_re, Complex.zero_im,
    zero_mul, sub_self, lt_self_iff_false] at hab
  refine ⟨‖a‖⁻¹ • a, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  · refine ⟨‖a‖⁻¹, 0, inv_nonneg.mpr (norm_nonneg a), le_rfl, ?_⟩
    change _ = ‖a‖⁻¹ • a + (0 : ℝ) • b
    rw [zero_smul, add_zero]

lemma realIncidentUnitLink_isClosed (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    IsClosed (realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) :=
  isClosed_sphere.inter (isClosed_positiveCone _ _
    (realIncidentRays_cross_pos Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz γ))

include hc in
lemma realIncidentUnitLink_union_preconnected (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    IsPreconnected (⋃ γ : incidentTiles Γ o z.val,
      realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) := by
  have hdistrib : (⋃ γ : incidentTiles Γ o z.val,
      realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) =
      sphere 0 1 ∩ ⋃ γ : incidentTiles Γ o z.val, positiveCone
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2 := by
    simp only [realIncidentUnitLink, inter_iUnion]
  rw [hdistrib]
  by_cases hzi : z.val ∈ interior C
  · rw [realIncidentCones_cover_of_interior Γ C o hInv f hcenter hclosure hpoint hsub hcompact z
    hz hzi, inter_univ]
    exact isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _
  · have hzb : z.val ∈ frontier C := by
      rw [hc.frontier_eq]
      exact ⟨z.property.2, hzi⟩
    obtain ⟨L, hw, he⟩ := realIncidentCones_halfplane Γ C o hInv hc f hcenter hclosure hpoint hsub
      hcompact hconv ho hgeo z hz hzb
    rw [he]
    exact (halfplane_unitLink_isPathConnected L (klein o - klein z) hw).isConnected.isPreconnected

include hc in
/-- True finite link chains at every original vertex, including physical-boundary vertices. -/
theorem real_incident_unitLink_chain (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) :
    TransGen (fun a b : incidentTiles Γ o z.val =>
      (realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz a ∩
        realIncidentUnitLink Γ C o hInv f hcenter hclosure hpoint hsub z hz b).Nonempty) γ δ :=
  WP.Geometry.FiniteClosedCovers.transGen_intersections_of_finite_closed_cover _
    (realIncidentUnitLink_union_preconnected Γ C o hInv hc f hcenter hclosure hpoint hsub hcompact
      hconv ho hgeo z hz)
    (realIncidentUnitLink_isClosed Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz) γ δ
    (realIncidentUnitLink_nonempty Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz γ)
    (realIncidentUnitLink_nonempty Γ C o hInv f hcenter hclosure hpoint hsub hcompact z hz δ)


end WP.Geometry.HyperbolicModel.ConvexDomain
