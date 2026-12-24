import Papers.WP.Proof.Local.CarrierRootedCut.Root
import Papers.WP.Proof.Critical.TrueCutRecording.Window
import Papers.WP.Proof.Local.JointCarrierTopology.Euler

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.BadCarrierRecord
open WP.Critical
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.CarrierCut WP.V5.CarrierRootedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(l:SL2Lift (sourceDeck B.surface))
local instance badCarrierRecordDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance badCarrierRecordFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)

/-- A true root of the COMPLETE physical boundary cut has the SAME full
area and Euler as the original support, so strict area>2pi excludes the
GENUINE descriptor's (0,2,1) type. No weak orbit tag or completion equality
is substituted for this measured actual-root argument. -/
theorem exists_bad_boundary_root (Q:IntrinsicPiece B)(QD:IntrinsicRegionData B Q)
    (QB:IntrinsicBoundaryData B Q)(hne:(Q.point '' intrinsicInterior Q.model).Nonempty)
    (hArea:ENNReal.ofReal (2*Real.pi)<Q.model.surface.area univ)(A:ℝ)
    (hA:Q.model.surface.area univ≤ENNReal.ofReal A) :
    ∃c:Fin (boundaryDescriptor B hc l beta Q QB).components,
      (Q.point '' intrinsicInterior Q.model=
        (boundaryPiece B hc l beta Q QB c).point '' intrinsicInterior (boundaryPiece B hc l beta Q QB c).model) ∧
      ((boundaryPiece B hc l beta Q QB c).model.negativeEuler:ℝ)≤WP.V5.Stage1.JointTopology.eulerCap A ∧
      ¬((boundaryDescriptor B hc l beta Q QB).genus c=0 ∧
        CutGraphData.cuspCount (boundaryDescriptor B hc l beta Q QB) c=2 ∧
        CutGraphData.degree (boundaryDescriptor B hc l beta Q QB) c=1) := by
  obtain ⟨c,hY,_hUnique⟩:=exists_unique_boundary_root B hc l beta Q QD QB hne
  obtain ⟨hPA,_hEuler⟩:=boundary_root_area_euler B hc l beta Q QD QB c hY
  have hcap:=WP.V5.Stage1.JointTopology.negativeEuler_le_of_physical_area
    (boundaryPiece B hc l beta Q QB c).model A (by rw [hPA];exact hA)
  refine ⟨c,hY,by exact_mod_cast hcap,?_⟩
  rintro ⟨hg,ha,hb⟩
  have hgP:(boundaryPiece B hc l beta Q QB c).model.genus=0:=
    (pieceAt_genus B hc l _ _ _ _ beta c).trans hg
  have haP:(boundaryPiece B hc l beta Q QB c).model.cusps=2:=
    (pieceAt_cusps B hc l _ _ _ _ beta c).trans ha
  have hbP:(boundaryPiece B hc l beta Q QB c).model.boundaries=1:=
    (pieceAt_boundaries B hc l _ _ _ _ beta c).trans hb
  have he:=(boundaryPiece B hc l beta Q QB c).model.euler_eq
  have hm:(boundaryPiece B hc l beta Q QB c).model.negativeEuler=1:=by omega
  have hmass:(boundaryPiece B hc l beta Q QB c).model.surface.area univ=ENNReal.ofReal (2*Real.pi):=by
    rw [(boundaryPiece B hc l beta Q QB c).model.gauss_bonnet,hm]
    simp only [Nat.cast_one,mul_one]
  have hSame:Q.model.surface.area univ=ENNReal.ofReal (2*Real.pi):=hPA.symm.trans hmass
  rw [hSame] at hArea
  exact lt_irrefl _ hArea

end WP.V5.Stage1.BadCarrierRecord
