import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalDistance

/-! A nearest translate excluded from a subgroup containing the cuff. -/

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

variable (H : Subgroup G)

def excluded : Set ℍ := walls {j | ∃ g : G, g ∉ H ∧ move hG g i = j}

theorem excluded_smul {a : G} (ha : a ∈ H) {z : ℍ} (hz : z ∈ excluded hG i H) :
    a • z ∈ excluded hG i H := by
  obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := hz
  refine ⟨_, ⟨a * g, ?_, rfl⟩, ?_⟩
  · intro hp
    exact hg (inv_mul_cancel_left a g ▸ H.mul_mem (H.inv_mem ha) hp)
  rw [move_mul]
  exact ⟨z, h, rfl⟩

private theorem nearest_closed {X : Type} [MetricSpace X] [ProperSpace X]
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

set_option maxHeartbeats 400000 in
-- Compact minimization uses the subgroup and metric actions simultaneously.
theorem shortest (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) {x : ℝ} (hx : period o ho i G x)
    (hH : H ≠ ⊤) (hfix : ∀ a : G, move hG a i = i → a ∈ H) :
    ∃ s t : ℝ, 0 ≤ t ∧ ray o ho i s t ∈ excluded hG i H ∧
      ∀ u : ℝ, ∀ z ∈ excluded hG i H, t ≤ dist (ray o ho i u 0) z := by
  let V := excluded hG i H
  have hn : V.Nonempty := by
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
      by_contra! h
      exact hH (top_unique fun a _ => h a)
    exact ⟨g • ray o ho i 0 0, _, ⟨g, hg, rfl⟩, _, ray_begin o ho i 0, rfl⟩
  have hp : Continuous (fun a : ℝ => (a, (0 : ℝ))) := by fun_prop
  have hf := (ray_continuous o ho i).comp hp
  have hcl : IsClosed V := closed_walls hb _
  obtain ⟨a, w, hw, ha⟩ := nearest_closed hcl hn _ hf hx.1
  have hU : w ∈ U := by
    obtain ⟨j, _, hj⟩ := hw
    exact hc.frontier_subset (j.property.choose_spec.2 hj)
  obtain ⟨s, t, ht, rfl⟩ := ray_covers o ho i hv w hU
  refine ⟨s, t, ht, hw, fun u z hz => ?_⟩
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hx.1 u 0
  rw [zero_add, zsmul_eq_mul] at hk
  obtain ⟨b, hb', hs⟩ := shift_fix hG o ho i hx k
  calc
    t ≤ dist (ray o ho i a 0) (ray o ho i s t) := ray_nearest o ho i s t a ht
    _ ≤ dist (ray o ho i (u + k * x) 0) (b • z) :=
      ha _ (Ico_subset_Icc_self hk) _ (excluded_smul hG i H (hfix _ hb') hz)
    _ = dist (ray o ho i u 0) z := by
      rw [← ray_shift o ho i hs]
      exact (isometry_smul ℍ (b : SL(2, ℝ))).dist_eq _ _

end WP.Geometry.HyperbolicGaps.Normal
