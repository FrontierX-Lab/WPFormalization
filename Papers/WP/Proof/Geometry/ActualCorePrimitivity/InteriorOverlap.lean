import Papers.WP.Proof.Geometry.ActualCoreEmbedding.Fibers
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CorePrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- An ACTUAL ambient deck carrying one core-interior point to another
lies in the TRUE monodromy subgroup, by the proved actual interior fibers. -/
theorem deck_mem_of_core_interior_overlap (a : l.group) (x : ℍ)
    (hx : x ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (hax : a • x ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :
    a ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := by
  have hp : B.surface.project x = B.surface.project (a • x) :=
    (CarrierMonodromy.source_project_smul B.surface hc l a x).symm
  obtain ⟨b, hb, he⟩ := (CoreEmbedding.original_projection_fibers_on_core_interior
    B hc l s z hz x (a • x) hx hax).mp hp
  have hba : b = a := IsCancelSMul.right_cancel _ _ x he
  exact hba ▸ hb

end WP.V5.Stage1.CorePrimitive
