import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortest

/-! The active returns together with the cuff generate the deck group. -/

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

set_option maxHeartbeats 900000 in
-- The first-contact and metric estimates share all group-action instances.
theorem generate [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) {x : ℝ} (hx : period o ho i G x)
    (H : Subgroup G) (hfix : ∀ a : G, move hG a i = i → a ∈ H)
    (hr : ∀ a : G, active (event hG o ho i) (move hG a i) → a ∈ H) : H = ⊤ := by
  by_contra h
  obtain ⟨s, t, ht, hz, hm⟩ := shortest hG o ho i H hc hv hb hx h hfix
  obtain ⟨_, ⟨g, hg, rfl⟩, hw⟩ := hz
  have hh : event hG o ho i (move hG g i) s t :=
    ⟨fun e => hg (hfix g e.symm), ht, Or.inl hw⟩
  obtain ⟨j, v, he, hmin⟩ :=
    (regular_event hG o ho i hc hv hb).exists_first
      (show s ∈ region (event hG o ho i) (move hG g i) from ⟨t, hh⟩)
  have hact : active (event hG o ho i) j := ⟨s, v, he, hmin⟩
  have hvt := hmin _ _ hh
  rcases he.2.2 with hj|⟨a, rfl, u, hu, huv, hu'⟩
  · rcases hvt.eq_or_lt with rfl|hl
    · have hj' : j = move hG g i :=
        Classical.byContradiction fun hn =>
          Set.disjoint_left.mp (boundaryWall_disjoint U hb _ _ hn) hj hw
      exact hg (hr g (hj' ▸ hact))
    have hi := passes _ s v t (path_starts o ho i j hc hv hb he.1 s)
      ((path_zero_iff o ho i j s v).mp hj) he.2.1 hl
    rw [mul_smul] at hi
    exact hi.not_ge (wall_inside_nonneg U hv o ho j _
      (hc.frontier_subset ((move hG g i).property.choose_spec.2 hw)))
  have hz' : ray o ho i s t ∈ excluded hG i H := ⟨_, ⟨g, hg, rfl⟩, hw⟩
  have h₀ := hm s _ (excluded_smul hG i H (H.inv_mem (hr a hact)) hz')
  have iso : Isometry (fun z : ℍ => a • z) := isometry_smul ℍ (a : SL(2, ℝ))
  rw [← iso.dist_eq, smul_inv_smul] at h₀
  have h₁ := dist_triangle (a • ray o ho i s 0) (ray o ho i s v) (ray o ho i s t)
  rw [ray_dist o ho i s v t hvt, ← hu', iso.dist_eq, ray_dist o ho i s 0 u hu]
    at h₁
  linarith

end WP.Geometry.HyperbolicGaps.Normal
