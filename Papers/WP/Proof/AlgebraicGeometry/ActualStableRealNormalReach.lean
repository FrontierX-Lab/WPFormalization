import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMarkingCodes

/-! Every other boundary component receives a first-contact chord. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


def wallOrbit (j : BoundaryWall U) := walls {k | ∃ g : G, move hG g j = k}

theorem orbit_smul {j : BoundaryWall U} (a : G) {z : ℍ} (hz : z ∈ wallOrbit hG j) :
    a • z ∈ wallOrbit hG j := by
  obtain ⟨_,⟨g,rfl⟩,h⟩ := hz
  refine ⟨_,⟨a * g,rfl⟩,?_⟩
  rw [move_mul]
  exact ⟨z,h,rfl⟩

private theorem closest_to_wall {X : Type} [MetricSpace X] [ProperSpace X]
    {V : Set X} (hc : IsClosed V) (hn : V.Nonempty) (f : ℝ → X) (hf : Continuous f)
    {x : ℝ} (hx : 0 < x) :
    ∃ a : ℝ, ∃ w ∈ V, ∀ b ∈ Icc 0 x, ∀ z ∈ V, dist (f a) w ≤ dist (f b) z := by
  have hk : IsCompact (Icc (0 : ℝ) x) := isCompact_Icc
  have h : Continuous (fun u : ℝ => infDist (f u) V) := (continuous_infDist_pt V).comp hf
  obtain ⟨a, _, ha⟩ := hk.exists_isMinOn (nonempty_Icc.mpr hx.le) h.continuousOn
  obtain ⟨w, hw, he⟩ := hc.exists_infDist_eq_dist hn (f a)
  refine ⟨a, w, hw, fun b hb z hz => ?_⟩
  rw [← he]
  exact (ha hb).trans (infDist_le_dist_of_mem hz)


theorem closest_image (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) {x : ℝ} (hx : period o ho i G x)
    (j : BoundaryWall U) :
    ∃ s t : ℝ, 0 ≤ t ∧ ray o ho i s t ∈ wallOrbit hG j ∧
      ∀ u : ℝ, ∀ z ∈ wallOrbit hG j, t ≤ dist (ray o ho i u 0) z := by
  let V := wallOrbit hG j
  have hn : V.Nonempty :=
    ⟨(1 : G) • ray o ho j 0 0, _, ⟨1,rfl⟩, _, ray_begin o ho j 0, rfl⟩
  have hp : Continuous (fun a : ℝ => (a, (0 : ℝ))) := by fun_prop
  have hf := (ray_continuous o ho i).comp hp
  have hcl : IsClosed V := closed_walls hb _
  obtain ⟨a, w, hw, ha⟩ := closest_to_wall hcl hn _ hf hx.1
  have hU : w ∈ U := by
    obtain ⟨j, _, hj⟩ := hw
    exact hc.frontier_subset (j.property.choose_spec.2 hj)
  obtain ⟨s, t, ht, rfl⟩ := ray_covers o ho i hv w hU
  refine ⟨s, t, ht, hw, fun u z hz => ?_⟩
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hx.1 u 0
  rw [zero_add, zsmul_eq_mul] at hk
  obtain ⟨b, _, hs⟩ := shift_fix hG o ho i hx k
  calc
    t ≤ dist (ray o ho i a 0) (ray o ho i s t) := ray_nearest o ho i s t a ht
    _ ≤ dist (ray o ho i (u + k * x) 0) (b • z) :=
      ha _ (Ico_subset_Icc_self hk) _ (orbit_smul hG b hz)
    _ = dist (ray o ho i u 0) z := by
      rw [← ray_shift o ho i hs]
      exact (isometry_smul ℍ (b : SL(2, ℝ))).dist_eq _ _


theorem reaches_component [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) {x : ℝ} (hx : period o ho i G x)
    {k : BoundaryWall U} (hn : ¬incoming hG i k) :
    ∃ g : G, active (event hG o ho i) (move hG g k) := by
  obtain ⟨s,t,ht,hz,hm⟩ := closest_image hG o ho i hc hv hb hx k
  obtain ⟨_,⟨g,rfl⟩,hw⟩ := hz
  by_contra! hg
  have hh : event hG o ho i (move hG g k) s t :=
    ⟨fun e => hn ⟨g⁻¹,by rw [e,move_inv]⟩,ht,Or.inl hw⟩
  obtain ⟨j, v, he, hmin⟩ :=
    (regular_event hG o ho i hc hv hb).exists_first
      (show s ∈ region (event hG o ho i) (move hG g k) from ⟨t, hh⟩)
  have hact : active (event hG o ho i) j := ⟨s, v, he, hmin⟩
  have hvt := hmin _ _ hh
  rcases he.2.2 with hj|⟨a, rfl, u, hu, huv, hu'⟩
  · rcases hvt.eq_or_lt with rfl|hl
    · have hj' : j = move hG g k :=
        Classical.byContradiction fun hn =>
          Set.disjoint_left.mp (boundaryWall_disjoint U hb _ _ hn) hj hw
      exact hg g (hj' ▸ hact)
    have hi := passes _ s v t (path_starts o ho i j hc hv hb he.1 s)
      ((path_zero_iff o ho i j s v).mp hj) he.2.1 hl
    rw [mul_smul] at hi
    exact hi.not_ge (wall_inside_nonneg U hv o ho j _
      (hc.frontier_subset ((move hG g k).property.choose_spec.2 hw)))
  have hz' : ray o ho i s t ∈ wallOrbit hG k := ⟨_,⟨g,rfl⟩,hw⟩
  have h₀ := hm s _ (orbit_smul hG a⁻¹ hz')
  have iso : Isometry (fun z : ℍ => a • z) := isometry_smul ℍ (a : SL(2, ℝ))
  rw [← iso.dist_eq, smul_inv_smul] at h₀
  have h₁ := dist_triangle (a • ray o ho i s 0) (ray o ho i s v) (ray o ho i s t)
  rw [ray_dist o ho i s v t hvt, ← hu', iso.dist_eq, ray_dist o ho i s 0 u hu]
    at h₁
  linarith

end WP.Geometry.HyperbolicGaps.Normal
