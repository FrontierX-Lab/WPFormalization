import Papers.WP.Proof.Local.PreassignedCut.NativeComponents

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.RecordSheet
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z∈cutOpen l.group F)
include hz

/-- The actual finite cut component is exactly the corresponding component
of the ORIGINAL ambient preimage of its actual physical image. -/
theorem actual_cut_component_eq_image_component :
    cutComponent l.group F z=connectedComponentIn
      (B.surface.project ⁻¹' sourceImage B hc l F z) z :=by
  let U:=B.surface.project ⁻¹' sourceImage B hc l F z
  have hCU : cutComponent l.group F z⊆U:=by
    intro x hx
    change B.surface.project x∈sourceImage B hc l F z
    rw [sourceImage_eq B hc l F z]
    exact ⟨x,hx,rfl⟩
  apply le_antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_cutComponent l.group F z hz) hCU
  · exact connectedComponentIn_mono z (sourceImage_preimage_cutOpen B hc l F z)

/-- Literal closed native cut domain, not an arbitrary homeomorphic or
isometric model, over the SAME physical ambient image. -/
theorem actual_cut_domain_eq_image_sheet :
    pieceDomain l.group F z=closure (connectedComponentIn
      (B.surface.project ⁻¹' sourceImage B hc l F z) z) :=by
  exact congrArg closure (actual_cut_component_eq_image_component B hc l F z hz)

end WP.V5.Stage1.RecordSheet
