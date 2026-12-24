import Papers.WP.Proof.Local.HullComponents.Closure

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.HullComponents
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.GraphOrbits
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

/-- A genuine graph-component hull interior is the ACTUAL lift component
of the SAME selected physical support. Existing ordinary support geometry
is used only with its literal hull image and proved component independence. -/
theorem support_lift_eq_hull_interior (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (P : SupportingPieceData B F)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F))
    (p : UpperHalfPlane) (hp : p ∈ interior (closedGeodesicHull (liftedCarrierComponent B F c))) :
    connectedComponentIn (B.surface.project ⁻¹' (P.piece.point '' intrinsicInterior P.piece.model)) p=
      interior (closedGeodesicHull (liftedCarrierComponent B F c)) := by
  have hImage := component_hull_eq_support B hc F hConnected P c
  have he := hull_interior_eq_support_component B hc l F hConnected c p hp
  rwa [hImage] at he

/-- Taking closure gives the SAME complete closed hull, without ideal
points, arbitrary quotient realization, or a support/core equality field. -/
theorem support_lift_closure_eq_hull (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (F : Finset B.curves.Primitive) (hConnected : IsPreconnected (carrier B F))
    (P : SupportingPieceData B F)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B F))
    (p : UpperHalfPlane) (hp : p ∈ interior (closedGeodesicHull (liftedCarrierComponent B F c))) :
    closure (connectedComponentIn (B.surface.project ⁻¹' (P.piece.point '' intrinsicInterior P.piece.model)) p)=
      closedGeodesicHull (liftedCarrierComponent B F c) := by
  rw [support_lift_eq_hull_interior B hc l F hConnected P c p hp]
  exact hull_closure_interior _ ⟨p,hp⟩

end WP.V5.Local.HullComponents
