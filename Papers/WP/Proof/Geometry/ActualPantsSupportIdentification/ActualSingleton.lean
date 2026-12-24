import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.OpenImageIdentification
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support

/-! OWN actual singleton specialization. The same network-monodromy support
is constructed internally. Its genuine proved minimality supplies containment;
no assumed support identity, curve-pi1 surjection, or group equality is added. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsSupport
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical.PantsCluster WP.V5.Local WP.V5.Local.Joint
open WP.V5.Stage1.PrimitiveNetwork

/-- The support of the SAME original nonsimple singleton occupies exactly
this true containing pants. BC/LS/J/PC/PP are the existing ordinary generic
geodesic/planar interfaces; none asserts a pants filling or support identity. -/
theorem actual_singleton_open_image_eq (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (P : IntrinsicPiece B) (DP : IntrinsicRegionData B P) (BD : IntrinsicBoundaryData B P)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries = 1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (g : B.curves.Primitive) (hns : ¬ SimpleTrace B g)
    (hcont : B.curves.trace g ⊆ P.point '' intrinsicInterior P.model) :
    (actualNonsimpleSupport B hc l g hns).piece.point ''
        intrinsicInterior (actualNonsimpleSupport B hc l g hns).piece.model =
      P.point '' intrinsicInterior P.model := by
  let S := actualNonsimpleSupport B hc l g hns
  have hs : S.piece.point '' intrinsicInterior S.piece.model ⊆
      P.point '' intrinsicInterior P.model :=
    S.minimal P DP BD (by simpa only [Finset.mem_singleton,forall_eq] using hcont)
  have hn : (S.piece.point '' intrinsicInterior S.piece.model).Nonempty :=
    (primitive_trace_nonempty B g).mono (S.contains g (Finset.mem_singleton_self g))
  exact contained_open_image_eq B hc P S.piece DP S.region hp hb BC LS J PC PP hs hn

end WP.V5.Stage1.PantsSupport
