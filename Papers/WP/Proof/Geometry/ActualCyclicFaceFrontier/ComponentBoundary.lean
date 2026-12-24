import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.InclusionCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicFrontier
open Set _root_.Topology WP.Geometry.HyperbolicModel
open CyclicMetric

/-- A true component acquires no frontier point in the interior of its
original set. Local connectedness supplies an actual connected open
neighborhood, not a supplied boundary model. -/
theorem frontier_component_subset_frontier {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (T : Set X) (x : X) :
    frontier (connectedComponentIn T x) ⊆ frontier T := by
  intro p hp
  refine ⟨closure_mono (connectedComponentIn_subset T x) hp.1,?_⟩
  intro hpI
  let W := connectedComponentIn (interior T) p
  have hWo : IsOpen W := isOpen_interior.connectedComponentIn
  have hpW : p ∈ W := mem_connectedComponentIn hpI
  obtain ⟨w,hwW,hwC⟩ := mem_closure_iff.mp hp.1 W hWo hpW
  have hsub : W ⊆ connectedComponentIn T w :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hwW
      ((connectedComponentIn_subset (interior T) p).trans interior_subset)
  rw [←connectedComponentIn_eq hwC] at hsub
  exact hp.2 (interior_mono hsub (hWo.interior_eq.symm ▸ hpW))

/-- The actual component image's frontier in the COMPLETE stabilizer
quotient projects to the true frontier of the original subregion. This
also holds for a half-closed boundary cylinder; its cuff is not discarded. -/
theorem component_quotient_frontier_maps_frontier
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (x : ℍ) :
    let H := componentGroup Γ U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
    frontier A ⊆ SubgroupLoops.inclusion H Γ (componentGroup_le Γ U x) ⁻¹' frontier U := by
  let H := componentGroup Γ U x
  let V := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  change frontier (OrbitSurface.projection H '' V) ⊆
    SubgroupLoops.inclusion H Γ (componentGroup_le Γ U x) ⁻¹' frontier U
  intro p hp
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective H p
  have hw : w ∈ frontier V := by
    rw [←ConvexDomain.preimage_frontier H V (componentGroup_invariant Γ U x)]
    exact hp
  have hfront := frontier_component_subset_frontier (OrbitSurface.projection Γ ⁻¹' U) x hw
  have hpre := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
    (OrbitSurface.continuous_projection Γ) U
  rw [←hpre] at hfront
  exact hfront

end WP.V5.Stage1.CyclicFrontier
