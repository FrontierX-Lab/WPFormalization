import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Area
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Perimeter

/-! Full existing SingleCurvePieceData, genuinely assembled on the actual
own minimal support. Source returns no such record. -/
noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NonsimpleArea
open Set WP.V5.Local WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Stage1.PrimitiveNetwork

/-- Same actual original intrinsic piece, containment, whole formal 2L
perimeter, and 4L physical area. All own support/budget obligations are true
proofs; only the unrelated independent auxiliary area container is deferred. -/
def actualSingleCurvePieceData (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive)
    (hns : ¬SimpleTrace B γ) : SingleCurvePieceData B γ where
  piece := (actualNonsimpleSupport B hc l γ hns).piece
  contains := (actualNonsimpleSupport B hc l γ hns).contains γ (Finset.mem_singleton_self γ)
  boundary_length_le := actualNonsimpleSupport_boundaryLength_le B hc l γ hns
  area_le := actualNonsimpleSupport_area_toReal_le B hc l γ hns

end WP.V5.Stage1.NonsimpleArea
