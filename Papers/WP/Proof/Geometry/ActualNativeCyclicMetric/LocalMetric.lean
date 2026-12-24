import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentGroup

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CyclicMetric
open Set Metric WP.Geometry.HyperbolicModel

variable (H Γ : Subgroup SL(2,ℝ)) (hH : H ≤ Γ)
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The canonical inclusion of actual COMPLETE subgroup quotients is a
local isometry for the original Poincare quotient metrics. No finiteness
of either whole quotient area is assumed. This is not a global isometry
on an arbitrarily shaped subregion. -/
theorem inclusion_local_isometry (p : OrbitSurface H) :
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
    ∃ r > 0, Isometry (fun q : ball p r => SubgroupLoops.inclusion H Γ hH q.val) := by
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective H p
  obtain ⟨a,ha,hiΓ⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  obtain ⟨b,hb,hiH⟩ := OrbitSurface.exists_ball_projection_isometry H x
  let r := min a b
  refine ⟨r,lt_min ha hb,Isometry.of_dist_eq ?_⟩
  rintro ⟨q,hq⟩ ⟨s,hs⟩
  obtain ⟨u,hu,heu⟩ := (OrbitSurface.image_ball_projection H x r).symm ▸ hq
  obtain ⟨v,hv,hev⟩ := (OrbitSurface.image_ball_projection H x r).symm ▸ hs
  change dist (SubgroupLoops.inclusion H Γ hH q) (SubgroupLoops.inclusion H Γ hH s) = dist q s
  rw [←heu,←hev,SubgroupLoops.inclusion_projection,SubgroupLoops.inclusion_projection]
  exact (hiΓ.dist_eq ⟨u,ball_subset_ball (min_le_left a b) hu⟩
    ⟨v,ball_subset_ball (min_le_left a b) hv⟩).trans
      (hiH.dist_eq ⟨u,ball_subset_ball (min_le_right a b) hu⟩
        ⟨v,ball_subset_ball (min_le_right a b) hv⟩).symm

end WP.V5.Stage1.CyclicMetric
