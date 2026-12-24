import Papers.WP.Proof.Geometry.JointAreaAssembly.ActualFaces
import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.GraphPlane
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.GraphCusp

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.JointAreaAssembly
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.StrongTrace WP.V5.Stage1.FinitePrimitive
open WP.V5.Stage1.SheetFlags WP.V5.Stage1.SheetLength

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local notation "N" => catalogueNetwork B hc l s
variable [PreconnectedSpace (catalogueNetwork B hc l s).support]
  (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s, ¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "C" => graphFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
attribute [local instance] sourceDiscrete sourceFree componentDiscrete componentFree

/-- INTERNAL assembly only. The explicit cylinder proof parameter has not
been discharged here and is NOT a new source field or a whole W.2 claim.
Plane and cusp are actual proved producers. All cases use the SAME counted
graph-boundary measure, so summation preserves the exact factor two. -/
theorem actual_face_graph_bound_of_boundary_cylinder_estimate
    (hcylinder : ∀ c : C,
      IsBoundaryFillingCylinder (Q).model (Q).boundary
        (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c) →
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon c) ≤
        (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
          (graphBoundaryPart B hc l s z hz hNon c))
    (c : C) :
    (Q).model.surface.area (graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c) ≤
      (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
        (graphBoundaryPart B hc l s z hz hNon c) := by
  rcases actual_catalogue_face_full_alternatives B hc l s z hz hNon c with hp | hb | hcusp
  · exact PlaneArea.actual_plane_face_area_le_graph_boundary B hc l s z hz hNon c hp
  · exact hcylinder c hb
  · exact CuspCoordinate.actual_cusp_face_area_le_graph_boundary B hc l s z hz hNon c hcusp

/-- INTERNAL single-sum synthesis. It has an explicit, still-to-be-replaced
cylinder proof parameter and must not be associated as a whole source
result until Local's actual cylinder producer is imported and applied. -/
theorem actual_area_le_twice_original_periods_of_boundary_cylinder_estimate
    (hcylinder : ∀ c : C,
      IsBoundaryFillingCylinder (Q).model (Q).boundary
        (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c) →
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon c) ≤
        (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
          (graphBoundaryPart B hc l s z hz hNon c)) :
    (Q).model.surface.area univ ≤ 2*ENNReal.ofReal (∑ gamma ∈ s, B.curves.length gamma) := by
  rw [actual_catalogue_area_eq_tsum_faces B hc l s z hz hNon]
  have hb : (∑' c : C, (Q).model.surface.area
      (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c)) ≤
      ∑' c : C, (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
        (graphBoundaryPart B hc l s z hz hNon c) :=
    ENNReal.tsum_le_tsum (fun c =>
      actual_face_graph_bound_of_boundary_cylinder_estimate B hc l s z hz hNon hcylinder c)
  have hgraph := actual_model_graph_boundary_sum_le_original_periods B hc l s z hz hNon
  simp_rw [graphBoundaryPart_ambient_measure] at hgraph
  exact hb.trans hgraph

end WP.V5.Stage1.JointAreaAssembly
