import Papers.WP.Proof.Geometry.JointAreaAssembly.ConditionalSum
import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.GraphArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.JointAreaSource
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.FinitePrimitive

/-- The actual source catalogue has area at most twice its ORIGINAL
physical periods. All three face cases are supplied by proved producers;
no cylinder/area estimate is an explicit premise or source field. -/
theorem actual_catalogue_area_le_twice_original_periods
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    [PreconnectedSpace (catalogueNetwork B hc l s).support]
    (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s, ¬SimpleTrace B gamma) :
    (CoreAmbientCut.actualCorePiece B hc l s z hz (catalogueNetwork B hc l s)
      (catalogueNetwork_support B hc l s) hNon).model.surface.area univ ≤
      2*ENNReal.ofReal (∑ gamma ∈ s, B.curves.length gamma) :=
  JointAreaAssembly.actual_area_le_twice_original_periods_of_boundary_cylinder_estimate
    B hc l s z hz hNon (fun c hC =>
      CylinderAreaEstimate.actual_boundary_face_area_le_graph_boundary B hc l s z hz hNon c hC)

end WP.V5.Stage1.JointAreaSource
