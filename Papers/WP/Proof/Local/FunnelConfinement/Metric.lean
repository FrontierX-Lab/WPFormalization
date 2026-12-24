import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.FunnelConfinement
open WP.Geometry.HyperbolicDirichlet

/-- Two points in different ACTUAL complement components have a genuine
hyperbolic segment meeting C. No funnel coordinate, convexity, area, or
component-separation conclusion is an interface field. -/
theorem different_components_geodesic_meets (C : Set UpperHalfPlane)
    (x y : UpperHalfPlane) (_hx : x ∈ Cᶜ) (_hy : y ∈ Cᶜ)
    (hcc : connectedComponentIn Cᶜ x≠connectedComponentIn Cᶜ y) :
    ∃ z ∈ C, dist x z+dist z y=dist x y := by
  obtain ⟨a,ha,⟨s,hs⟩,⟨t,ht⟩,_⟩ := kleinSegment_isometric_line x y
  have hMeet : ∃ r ∈ uIcc s t, a r ∈ C := by
    by_contra! hn
    have hPre : IsPreconnected (a '' uIcc s t) := isPreconnected_uIcc.image a ha.continuous.continuousOn
    have hSub : a '' uIcc s t ⊆ Cᶜ := by
      rintro _ ⟨r,hr,rfl⟩
      exact hn r hr
    have hxA : x ∈ a '' uIcc s t := ⟨s,left_mem_uIcc,hs⟩
    have hyA : y ∈ a '' uIcc s t := ⟨t,right_mem_uIcc,ht⟩
    have hxy := hPre.subset_connectedComponentIn hxA hSub hyA
    exact hcc (connectedComponentIn_eq hxy)
  obtain ⟨r,hr,hC⟩ := hMeet
  refine ⟨a r,hC,?_⟩
  rw [←hs,←ht,ha.dist_eq,ha.dist_eq,ha.dist_eq]
  exact dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp (by simpa only [segment_eq_uIcc] using hr))

/-- Exact metric separator inequality in the ACTUAL Poincare plane. -/
theorem infDist_add_infDist_le_of_different_components (C : Set UpperHalfPlane)
    (x y : UpperHalfPlane) (hx : x ∈ Cᶜ) (hy : y ∈ Cᶜ)
    (hcc : connectedComponentIn Cᶜ x≠connectedComponentIn Cᶜ y) :
    infDist x C+infDist y C≤dist x y := by
  obtain ⟨z,hz,he⟩ := different_components_geodesic_meets C x y hx hy hcc
  have hxz := infDist_le_dist_of_mem (x := x) hz
  have hyz := infDist_le_dist_of_mem (x := y) hz
  rw [dist_comm y z] at hyz
  linarith

end WP.V5.Local.FunnelConfinement
