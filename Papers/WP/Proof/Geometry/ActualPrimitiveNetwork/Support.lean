import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Actual
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Support

/-! Actual singleton nonsimple supporting piece, through the TRUE finite
network monodromy and same original core. No support creator is a field. -/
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

lemma actualPrimitiveNetwork_support_carrier :
    (actualPrimitiveNetwork B hc l γ).support = carrier B {γ} := by
  rw [actualPrimitiveNetwork_support]
  simp [carrier]

theorem actualPrimitiveNetwork_preconnected :
    PreconnectedSpace (actualPrimitiveNetwork B hc l γ).support := by
  apply isPreconnected_iff_preconnectedSpace.mp
  rw [actualPrimitiveNetwork_support]
  change IsPreconnected (B.surface.project '' range (B.curves.representative γ).axis)
  rw [← Set.range_comp]
  exact isPreconnected_range (curveParam_lipschitz B γ).continuous

local instance primitiveNetworkPreconnected :
    PreconnectedSpace (actualPrimitiveNetwork B hc l γ).support :=
  actualPrimitiveNetwork_preconnected B hc l γ

lemma singleton_axis_point :
    B.surface.project ((B.curves.representative γ).axis 0) ∈ carrier B {γ} := by
  apply mem_iUnion₂.mpr
  exact ⟨γ, Finset.mem_singleton_self γ, _, mem_range_self 0, rfl⟩

/-- The FULL existing support record is genuinely constructed for the
original nonsimple singleton. It retains same-source hull equality, actual
region/boundary, intrinsic completion, primitive catalogue, and minimality.
No area/length/topology budget is inserted into this qualitative constructor. -/
def actualNonsimpleSupport (hns : ¬SimpleTrace B γ) : SupportingPieceData B {γ} :=
  CoreAmbientCut.actualSupportingPieceData B hc l {γ}
    ((B.curves.representative γ).axis 0) (singleton_axis_point B γ)
    (actualPrimitiveNetwork B hc l γ) (actualPrimitiveNetwork_support_carrier B hc l γ)
    (Or.inr ⟨γ, Finset.mem_singleton_self γ, hns⟩)

end WP.V5.Stage1.PrimitiveNetwork
