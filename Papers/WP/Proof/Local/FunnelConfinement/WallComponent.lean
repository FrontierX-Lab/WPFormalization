import Papers.WP.Proof.Local.FunnelConfinement.Frame
import Papers.WP.Proof.Geometry.ActualReflectionChamberCover

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FunnelConfinement
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.FiniteCut

/-- Actual complement components of a closed convex geodesic-boundary
core are its true boundary-wall outside halfplanes. This uses the proved
plane wall geometry, with no funnel-atlas or desired component dictionary
added as a premise. -/
theorem complement_component_eq_wallOutside (C : Set UpperHalfPlane) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (o : UpperHalfPlane) (ho : o ∈ interior C)
    (i : BoundaryWall C) (x : UpperHalfPlane) (hx : x ∈ wallOutside C o ho i) :
    connectedComponentIn Cᶜ x=wallOutside C o ho i := by
  have hsub : wallOutside C o ho i ⊆ Cᶜ := fun z hz =>
    Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hz
  have hxC : x ∈ Cᶜ := hsub hx
  let P := wallFrame C o ho i
  let f : UpperHalfPlane → ℝ := fun z => (P⁻¹ • z).re
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hn : ∀ z ∈ connectedComponentIn Cᶜ x, f z≠0 := by
    intro z hz he
    have haxis : z ∈ i.val := (wallFrame_spec C o ho i).1 ▸ (frame_axis_iff P z).mpr he
    exact connectedComponentIn_subset Cᶜ x hz (hc.frontier_subset (i.property.choose_spec.2 haxis))
  apply Subset.antisymm
  · intro y hy
    rcases same_strict_sign isPreconnected_connectedComponentIn f hf.continuousOn hn x y
      (mem_connectedComponentIn hxC) hy with hp | hn'
    · exact (hx.not_gt hp.1).elim
    · exact hn'.2
  · exact (wallOutside_preconnected C o ho i).subset_connectedComponentIn hx hsub

/-- Existence of the actual wall of any exterior root component is now a
conclusion of genuine original plane geometry, not an external dictionary. -/
theorem exists_root_component_wall (C : Set UpperHalfPlane) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : UpperHalfPlane) (ho : o ∈ interior C) (x : UpperHalfPlane) (hx : x∉C) :
    ∃ i : BoundaryWall C, x ∈ wallOutside C o ho i ∧
      connectedComponentIn Cᶜ x=wallOutside C o ho i := by
  obtain ⟨i,hi⟩ := outside_covered_by_walls C hc hgeo o ho x hx
  exact ⟨i,hi,complement_component_eq_wallOutside C hc hconv o ho i x hi⟩

end WP.V5.Local.FunnelConfinement
