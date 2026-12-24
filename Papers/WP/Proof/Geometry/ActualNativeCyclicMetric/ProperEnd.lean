import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.ComponentBoundary
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.CyclicImage
import Papers.WP.Proof.External.ShortComplementaryRegionGeometry

/-! The actual closed annular end has a noncompact, finite-area closed
image with compact frontier in its actual stabilizer quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CyclicMetric

open WP.Geometry.HyperbolicModel WP.V5.Stage1.CyclicFrontier
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.ShortConfiguration

private theorem proper_end_noncompact {X : Type*} [MetricSpace X]
    {f : ClosedLoop X} (E : CuspEndBoundedBy f) : ¬ IsCompact (range E.map) := by
  intro hc
  let U := range E.map
  let e : (LoopCircle × Ici (0:ℝ)) ≃ₜ U := E.closedEmbedding.isEmbedding.toHomeomorph
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let h : U → ℝ := fun y => (e.symm y).2.val
  have hcont : Continuous h := continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
  obtain ⟨R,hR⟩ := (isCompact_range hcont).bddAbove
  let p : LoopCircle × Ici (0:ℝ) :=
    (Quot.mk loopCircleEndpoint (0 : unitInterval),⟨max 0 (R+1),mem_Ici.mpr (le_max_left _ _)⟩)
  have hP : h (e p) ≤ R := hR (mem_range_self _)
  have heq : h (e p) = max 0 (R+1) := by
    change (e.symm (e p)).2.val = _
    rw [e.symm_apply_apply]
  rw [heq] at hP
  linarith only [hP,le_max_right (0:ℝ) (R+1)]

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The proper physical end of the original quotient remains closed and
noncompact above it. A single lift of its true compact cuff contains the
entire frontier in the stabilizer quotient, and its physical area is exact. -/
theorem proper_cylinder_component_geometry (f : ClosedLoop (OrbitSurface Γ))
    (E : CuspEndBoundedBy f) (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ range E.map) :
    let U := range E.map
    let H := componentGroup Γ U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
    IsClosed A ∧ ¬ IsCompact A ∧ IsCompact (frontier A) ∧
      OrbitSurface.area H A = OrbitSurface.area Γ U := by
  let U := range E.map
  let H := componentGroup Γ U x
  let V := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
  let A := OrbitSurface.projection H '' V
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  let e : (LoopCircle × Ici (0:ℝ)) ≃ₜ U := E.closedEmbedding.isEmbedding.toHomeomorph
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace LoopCircle :=
    (show Function.Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace
      continuous_quot_mk
  let : ContractibleSpace (Ici (0:ℝ)) :=
    (convex_Ici (0:ℝ)).contractibleSpace ⟨0,by simp⟩
  let : PathConnectedSpace U := e.pathConnectedSpace
  have hU : IsClosed U := E.closedEmbedding.isClosed_range
  have hPre : IsClosed (OrbitSurface.projection Γ ⁻¹' U) :=
    hU.preimage (OrbitSurface.continuous_projection Γ)
  have hV : IsClosed V := by
    change IsClosed (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x)
    rw [connectedComponentIn_eq_image (show x ∈ OrbitSurface.projection Γ ⁻¹' U from hx)]
    exact hPre.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hA : IsClosed A :=
    ConvexDomain.imageDomain_closed H V (componentGroup_invariant Γ U x) hV
  let j := SubgroupLoops.inclusion H Γ (componentGroup_le Γ U x)
  have hImg : j '' A = U := inclusion_image_component_eq_region Γ U x hx
  have hNo : ¬ IsCompact A := by
    intro hc
    apply proper_end_noncompact E
    change IsCompact U
    rw [←hImg]
    exact hc.image j.continuous
  have hBoundary : f.trace ⊆ U := E.frontier_eq ▸ hU.frontier_subset
  have h0 : f.map 0 ∈ U := hBoundary (mem_range_self 0)
  obtain ⟨x0,hx0,hp0⟩ := (component_image_eq_region Γ U x hx).symm ▸ h0
  obtain ⟨F,hF,hF0⟩ := (OrbitSurface.projection_isCoveringMap Γ).exists_path_lifts f.map x0 hp0.symm
  have hFAt (t : unitInterval) : OrbitSurface.projection Γ (F t) = f.map t := congrFun hF t
  have hV_F : range F ⊆ V := by
    have hFSub : range F ⊆ OrbitSurface.projection Γ ⁻¹' U := by
      rintro y ⟨t,rfl⟩
      change OrbitSurface.projection Γ (F t) ∈ U
      rw [hFAt t]
      exact hBoundary (mem_range_self t)
    have hComp := (isConnected_range F.continuous).isPreconnected.subset_connectedComponentIn
      (show x0 ∈ range F from ⟨0,hF0⟩) hFSub
    rwa [←connectedComponentIn_eq hx0] at hComp
  have hFront : frontier A ⊆ OrbitSurface.projection H '' range F := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hA.frontier_subset hy
    have hy' := component_quotient_frontier_maps_frontier Γ U x hy
    change OrbitSurface.projection Γ z ∈ frontier U at hy'
    rw [E.frontier_eq] at hy'
    obtain ⟨t,ht⟩ := hy'
    have he : OrbitSurface.projection Γ (F t) = OrbitSurface.projection Γ z :=
      (hFAt t).trans ht
    exact ⟨F t,mem_range_self t,(component_projection_eq_iff Γ U x (F t) z
      (hV_F (mem_range_self t)) hz).mpr he⟩
  have hCompF := (isCompact_range F.continuous).image (OrbitSurface.continuous_projection H)
  have hCompFront : IsCompact (frontier A) :=
    hCompF.of_isClosed_subset isClosed_frontier hFront
  exact ⟨hA,hNo,hCompFront,component_area_eq_region Γ U hU.measurableSet x hx⟩

end WP.V5.Stage1.CyclicMetric
