import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Neighborhood
import Papers.WP.Proof.Critical.ActualSurvivingBoundary.Perimeter

/-! Physical boundary length of the actual nonsimple support. This reuses
the already-proved complete surviving-cycle injection, retaining formal
side multiplicity. No RN metric perimeter or area field is added. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.PrimitiveNetwork
open Set WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive)

/-- The WHOLE actual supporting perimeter is at most twice the ORIGINAL
primitive length, including different formal sides with equal ambient image.
This uses the real network and its true original RN, never a desired budget. -/
theorem actualNonsimpleSupport_boundaryLength_le (hns : ¬SimpleTrace B γ) :
    boundaryLength (actualNonsimpleSupport B hc l γ hns).piece.boundary ≤
      2 * B.curves.length γ := by
  let N := actualPrimitiveNetwork B hc l γ
  let : PreconnectedSpace N.support := actualPrimitiveNetwork_preconnected B hc l γ
  obtain ⟨D, hD⟩ := actualNonsimpleSupport_neighborhood B hc l γ hns
  have h := SurvivingBoundary.actual_boundaryLength_le B hc l {γ}
    ((B.curves.representative γ).axis 0) (singleton_axis_point B γ) N
    (actualPrimitiveNetwork_support_carrier B hc l γ)
    (Or.inr ⟨γ, Finset.mem_singleton_self γ, hns⟩) D hD
  exact h.trans_eq (congrArg (fun t : ℝ => 2 * t) (actualPrimitiveNetwork_total_length B hc l γ))

end WP.V5.Stage1.PrimitiveNetwork
