import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CyclicFrontier
open Set _root_.Topology WP.Geometry.HyperbolicModel

/-- The EXISTING actual subgroup-inclusion quotient map is genuinely a
local homeomorphism, by the two original full covering projections. -/
theorem inclusion_isLocalHomeomorph
    (H Γ : Subgroup SL(2,ℝ)) (hH : H ≤ Γ)
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    IsLocalHomeomorph (SubgroupLoops.inclusion H Γ hH) := by
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  have hcomp : IsLocalHomeomorphOn
      ((SubgroupLoops.inclusion H Γ hH) ∘ OrbitSurface.projection H) univ :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.isLocalHomeomorphOn
  have hh := IsLocalHomeomorphOn.of_comp_right hcomp
    (OrbitSurface.projection_isCoveringMap H).isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ,(OrbitSurface.projection_surjective H).range_eq] at hh
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hh

end WP.V5.Stage1.CyclicFrontier
