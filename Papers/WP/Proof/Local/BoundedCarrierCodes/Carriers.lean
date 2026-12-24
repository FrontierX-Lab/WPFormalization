import Papers.WP.Proof.Local.BoundedCarrierCodes.Codes

/-! The ORIGINAL physical CarrierImage embeds in the finite genuine code
pool whenever its complete boundary image catalogue is short. A real
perimeter witness implies this property without claiming equality of
perimeters for independent presentations of the same open subset. -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance carrierDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance carrierFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (SP:SupportingPieceClassics B hc) (W:ℝ)

/-- This is a subset of the ORIGINAL source carrier family, not a range
subtype of codes used to manufacture surjectivity. -/
def ShortCarrier := {Y:CarrierImage B hc SP //
  boundaryCatalogue B (normalizedPiece B hc l SP Y)⊆B.curves.short W}

def shortCarrierCode (Y:ShortCarrier B hc l SP W) : BoundedRootedCode B hc l W :=
  ⟨⟨boundaryCatalogue B (normalizedPiece B hc l SP Y.val),Y.property,
      boundaryCatalogue_simple B _,
      fun a ha b hb hab=>boundaryCatalogue_disjoint B _ (normalizedBoundary B hc l SP Y.val) a b ha hb hab⟩,
    (sourceComponentIndex B hc l _ _ _ _ beta).symm (selectedRoot B hc l beta SP Y.val)⟩

theorem rawCode_shortCarrierCode (Y:ShortCarrier B hc l SP W) :
    rawCode B hc l W (shortCarrierCode B hc l beta SP W Y)=carrierCode B hc l beta SP Y.val:=rfl

theorem shortCarrierCode_injective : Function.Injective (shortCarrierCode B hc l beta SP W) := by
  intro Y Z he
  apply Subtype.ext
  apply carrierCode_injective B hc l beta SP
  exact congrArg (rawCode B hc l W) he

include beta in
theorem shortCarrierFinite : Finite (ShortCarrier B hc l SP W) := by
  letI:Finite (BoundedRootedCode B hc l W):=boundedRootedCodeFinite B hc l beta W
  exact Finite.of_injective (shortCarrierCode B hc l beta SP W)
    (shortCarrierCode_injective B hc l beta SP W)

@[instance_reducible] def shortCarrierFintype : Fintype (ShortCarrier B hc l SP W):=by
  letI:=shortCarrierFinite B hc l beta SP W
  exact Fintype.ofFinite _

theorem normalized_catalogue_short_of_perimeter (Y:CarrierImage B hc SP)
    (Q:IntrinsicPiece B) (QD:IntrinsicRegionData B Q) (QB:IntrinsicBoundaryData B Q)
    (hY:Q.point '' intrinsicInterior Q.model=Y.val) (hW:boundaryLength Q.boundary≤W) :
    boundaryCatalogue B (normalizedPiece B hc l SP Y)⊆B.curves.short W := by
  rw [normalized_catalogue B hc l SP Y Q QD QB hY]
  intro gamma hg
  apply (B.curves.mem_short W gamma).mpr
  have hsingle:B.curves.length gamma≤∑d∈boundaryCatalogue B Q,B.curves.length d:=
    Finset.single_le_sum (fun d _=>(B.curves.representative d).period_pos.le) hg
  exact hsingle.trans ((boundaryCatalogue_length_le B Q).trans hW)

end WP.V5.BoundedCodes
