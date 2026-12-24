import Papers.WP.Proof.Geometry.CompactConvexVertexFiberAngleTotals
import Mathlib.Analysis.Normed.Module.Connected

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CenterFans Axial

/-- The same closed halfplane has a connected unit-direction link, including its endpoints. -/
lemma halfplane_unitLink_isPathConnected (L : ℂ →L[ℝ] ℝ) (w : ℂ) (hw : L w < 0) :
    IsPathConnected (sphere (0 : ℂ) 1 ∩ {x | L x ≤ 0}) := by
  have hw0 : w ≠ 0 := by
    intro he
    simp only [he, map_zero, lt_self_iff_false] at hw
  let u := ‖w‖⁻¹ • w
  have hu : u ∈ sphere (0 : ℂ) 1 ∩ {x | L x ≤ 0} := by
    constructor
    · rw [mem_sphere_zero_iff_norm]
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr
        (norm_pos_iff.mpr hw0)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    · change L (‖w‖⁻¹ • w) ≤ 0
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg w)) hw.le
  refine ⟨u, hu, ?_⟩
  intro x hx
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
  let a : I → ℂ := fun t => (1 - (t : ℝ)) • x + (t : ℝ) • w
  have haL (t : I) : L (a t) ≤ 0 := by
    change L ((1 - (t : ℝ)) • x + (t : ℝ) • w) ≤ 0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) hx.2)
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 hw.le)
  have ha0 (t : I) : a t ≠ 0 := by
    intro he
    by_cases ht : (t : ℝ) = 0
    · have hh : x = 0 := by simpa only [a, ht, sub_zero, one_smul, zero_smul, add_zero] using he
      rw [hh, norm_zero] at hn
      norm_num at hn
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      have hneg : L (a t) < 0 := by
        change L ((1 - (t : ℝ)) • x + (t : ℝ) • w) < 0
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) hx.2)
          (mul_neg_of_pos_of_neg htpos hw)
      simp only [he, map_zero, lt_self_iff_false] at hneg
  have hcont : Continuous (fun t : I => ‖a t‖⁻¹ • a t) := by
    have ha : Continuous a := by unfold a; fun_prop
    exact ((ha.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (ha0 t))).smul ha)
  have hpath : JoinedIn (sphere (0 : ℂ) 1 ∩ {x | L x ≤ 0}) x u := by
    refine ⟨{ toFun := fun t => ‖a t‖⁻¹ • a t
              continuous_toFun := hcont
              source' := ?_
              target' := ?_ }, ?_⟩
    · change ‖(1 - (0 : ℝ)) • x + (0 : ℝ) • w‖⁻¹ •
        ((1 - (0 : ℝ)) • x + (0 : ℝ) • w) = x
      rw [sub_zero, one_smul, zero_smul, add_zero, hn, inv_one, one_smul]
    · change ‖(1 - (1 : ℝ)) • x + (1 : ℝ) • w‖⁻¹ •
        ((1 - (1 : ℝ)) • x + (1 : ℝ) • w) = u
      rw [sub_self, zero_smul, one_smul, zero_add]
    · intro t
      simp only [Path.coe_mk_mk]
      constructor
      · rw [mem_sphere_zero_iff_norm]
        simp only [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (ha0 t))),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ha0 t))]
      · change L (‖a t‖⁻¹ • a t) ≤ 0
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (haL t)
  exact hpath.symm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Finite ι]
local instance instFintype_wPFormalization : Fintype ι := Fintype.ofFinite ι
variable (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- The actual link piece of one original incident tile. -/
def restrictedIncidentUnitLink (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) : Set ℂ :=
  sphere 0 1 ∩ positiveCone
    (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
    (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2

/-- The genuine local halfplane germ supplies the entire restricted cone union. -/
lemma restrictedIncidentCones_halfplane (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (hzb : z.val ∈ frontier C) :
    ∃ L : ℂ →L[ℝ] ℝ, L (klein o - klein z) < 0 ∧
      (⋃ γ : incidentTiles Γ o z.val, positiveCone
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) =
          {v | L v ≤ 0} := by
  obtain ⟨P, r, hr, _, _, hfc, hfz, _, hgerm⟩ :=
    exists_actual_boundary_halfplane_germ C o hc hconv ho hgeo z.val hzb
  let F := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  let rays := restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz
  obtain ⟨ε, hε, _, hcones, hcover⟩ :=
    exists_restricted_incident_common_chart_radius Γ C o hInv hc f hcompact hmodel hcenter z hz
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

lemma restrictedIncidentUnitLink_nonempty (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    (restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz γ).Nonempty := by
  let a := (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
  let b := (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2
  have hab : 0 < cross a b :=
    restrictedIncidentRays_cross_pos Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  have ha : a ≠ 0 := by intro he; simp only [he, cross, Complex.zero_re, Complex.zero_im,
    zero_mul, sub_self, lt_self_iff_false] at hab
  refine ⟨‖a‖⁻¹ • a, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  · refine ⟨‖a‖⁻¹, 0, inv_nonneg.mpr (norm_nonneg a), le_rfl, ?_⟩
    change _ = ‖a‖⁻¹ • a + (0 : ℝ) • b
    rw [zero_smul, add_zero]

lemma restrictedIncidentUnitLink_isClosed (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    IsClosed (restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz γ) :=
  isClosed_sphere.inter (isClosed_positiveCone _ _
    (restrictedIncidentRays_cross_pos Γ C o hInv hc f hcompact hmodel hcenter z hz γ))

lemma restrictedIncidentUnitLink_union_preconnected (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    IsPreconnected (⋃ γ : incidentTiles Γ o z.val,
      restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz γ) := by
  have hdistrib : (⋃ γ : incidentTiles Γ o z.val,
      restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz γ) =
      sphere 0 1 ∩ ⋃ γ : incidentTiles Γ o z.val, positiveCone
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2 := by
    simp only [restrictedIncidentUnitLink, inter_iUnion]
  rw [hdistrib]
  by_cases hzi : z.val ∈ interior C
  · rw [restrictedIncidentCones_cover_of_interior Γ C o hInv hc f hcompact hmodel
      hcenter z hz hzi, inter_univ]
    exact isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _
  · have hzb : z.val ∈ frontier C := by
      rw [hc.frontier_eq]
      exact ⟨z.property.2, hzi⟩
    obtain ⟨L, hw, he⟩ := restrictedIncidentCones_halfplane Γ C o hInv hc f hcompact
      hmodel hcenter hconv ho hgeo z hz hzb
    rw [he]
    exact (halfplane_unitLink_isPathConnected L (klein o - klein z) hw).isConnected.isPreconnected

/-- True finite link chains at every original vertex, including physical-boundary vertices. -/
theorem restricted_incident_unitLink_chain (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (γ δ : incidentTiles Γ o z.val) :
    TransGen (fun a b : incidentTiles Γ o z.val =>
      (restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz a ∩
        restrictedIncidentUnitLink Γ C o hInv hc f hcompact hmodel hcenter z hz b).Nonempty) γ δ :=
  WP.Geometry.FiniteClosedCovers.transGen_intersections_of_finite_closed_cover _
    (restrictedIncidentUnitLink_union_preconnected Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo z hz)
    (restrictedIncidentUnitLink_isClosed Γ C o hInv hc f hcompact hmodel hcenter z hz) γ δ
    (restrictedIncidentUnitLink_nonempty Γ C o hInv hc f hcompact hmodel hcenter z hz γ)
    (restrictedIncidentUnitLink_nonempty Γ C o hInv hc f hcompact hmodel hcenter z hz δ)

end WP.Geometry.HyperbolicModel.ConvexDomain
