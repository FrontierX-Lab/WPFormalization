import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords
import Papers.WP.Proof.Local.CarrierCounting.Roots
import Papers.WP.Proof.Local.JointCarrierTopology.Euler
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceBudgets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.BoundedCarrierCount
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.CarrierCount
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- An AREA witness for the SAME original carrier bounds the TRUE root of
its preassigned actual code. No tuple-fibre nonzero hypothesis is required,
and no Euler estimate is inferred from perimeter. -/
theorem carrierRecord_eligible_of_physical_area (Y : CarrierImage B hc SP)
    (Q : IntrinsicPiece B) (QD : IntrinsicRegionData B Q)
    (hY : Q.point '' intrinsicInterior Q.model=Y.val)
    (A : ℝ) (hA : Q.model.surface.area univ≤ENNReal.ofReal A) :
    let q := carrierRecord B hc l beta SP Y
    q.root ∈ eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta)
      (WP.V5.Stage1.JointTopology.eulerCap A) := by
  let q := carrierRecord B hc l beta SP Y
  let P := recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  let PD := pieceAt_region B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root
  have hCode : recordCode B hc l q.catalogue q.simple q.disjoint beta q.root=carrierCode B hc l beta SP Y := rfl
  have hImage : P.point '' intrinsicInterior P.model=Y.val := by
    have hh := record_code_image B hc l q.catalogue q.simple q.disjoint beta q.root
    rw [hCode,codeImage_carrierCode] at hh
    exact hh.symm
  have hArea : P.model.surface.area univ=Q.model.surface.area univ :=
    PD.area_image.symm.trans ((congrArg B.surface.area (hImage.trans hY.symm)).trans QD.area_image)
  have hpArea : P.model.surface.area univ≤ENNReal.ofReal A := by rw [hArea];exact hA
  have hcap := (WP.V5.Stage1.JointTopology.topology_bounds_of_physical_area P.model A hpArea).2.1
  have hg := pieceAt_genus B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root
  have hbc := sourceBoundaryCount B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root
  apply (mem_eligibleRoots _ _ _).mpr
  refine ⟨?_,q.allIncident⟩
  change 2*(cutData B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta).genus q.root+
      (cutData B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta).boundaryCount q.root ≤ _
  rw [←hg,hbc]
  change 2*P.model.genus+(P.model.cusps+P.model.boundaries) ≤ _
  omega

/-- A true whole-formal perimeter witness makes the SAME recorded cut short;
its root cap still comes from physical area. This does not assume equal
perimeters for independently represented copies of the carrier. -/
theorem carrierRecord_bounded_of_physical_budget (Y : CarrierImage B hc SP)
    (Q : IntrinsicPiece B) (QD : IntrinsicRegionData B Q) (QB : IntrinsicBoundaryData B Q)
    (hY : Q.point '' intrinsicInterior Q.model=Y.val)
    (A W : ℝ) (hA : Q.model.surface.area univ≤ENNReal.ofReal A)
    (hW : boundaryLength Q.boundary≤W) :
    let q := carrierRecord B hc l beta SP Y
    q.catalogue⊆B.curves.short W ∧
      q.root ∈ eligibleRoots (recordDescriptor B hc l q.catalogue q.simple q.disjoint beta)
        (WP.V5.Stage1.JointTopology.eulerCap A) :=
  ⟨normalized_catalogue_short_of_perimeter B hc l SP W Y Q QD QB hY hW,
    carrierRecord_eligible_of_physical_area B hc l beta SP Y Q QD hY A hA⟩

end WP.V5.Stage1.BoundedCarrierCount
