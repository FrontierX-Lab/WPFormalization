import Papers.WP.Proof.Local.BoundedCarrierCounting.Counts
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceBudgets

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.BoundedRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- The preassigned ORIGINAL record piece has the bounded carrier's actual
area. Only area-image equalities are used, never a perimeter equality. -/
theorem actual_record_piece_area_le (A W : ℝ)
    (Y : PhysicalBoundedCarrier B hc SP A W) :
    let q:=carrierRecord B hc l beta SP Y.val
    let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
    P.model.surface.area univ≤ENNReal.ofReal A := by
  let q:=carrierRecord B hc l beta SP Y.val
  let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  obtain ⟨Q,QD,_QB,hY,hA,_hW⟩:=Y.property
  let PD:=pieceAt_region B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root
  have hCode : recordCode B hc l q.catalogue q.simple q.disjoint beta q.root=
      carrierCode B hc l beta SP Y.val := rfl
  have hImage : P.point '' intrinsicInterior P.model=Y.val.val := by
    have he:=record_code_image B hc l q.catalogue q.simple q.disjoint beta q.root
    rw [hCode,codeImage_carrierCode] at he
    exact he.symm
  have hArea : P.model.surface.area univ=Q.model.surface.area univ :=
    PD.area_image.symm.trans ((congrArg B.surface.area (hImage.trans hY.symm)).trans QD.area_image)
  change P.model.surface.area univ≤_
  rw [hArea]
  exact hA

/-- The SAME recorded model has true full formal perimeter bounded by its
actual root slot count times W. Source cusps add zero; parallel/loop sides
remain distinct. No perimeter is transported merely from a shared image. -/
theorem actual_record_piece_perimeter_le (A W : ℝ) (hW : 0≤W)
    (Y : PhysicalBoundedCarrier B hc SP A W) :
    let q:=carrierRecord B hc l beta SP Y.val
    let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
    boundaryLength P.boundary≤((WP.V5.Stage1.JointTopology.eulerCap A+2 : ℕ) : ℝ)*W := by
  let q:=carrierRecord B hc l beta SP Y.val
  let D:=recordDescriptor B hc l q.catalogue q.simple q.disjoint beta
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  have hh: q.catalogue⊆B.curves.short W ∧
      q.root∈eligibleRoots D (WP.V5.Stage1.JointTopology.eulerCap A) :=
    (boundedCarrierRecord B hc l beta SP A W Y).property
  have hcap:=((mem_eligibleRoots D _ q.root).mp hh.2).1
  have hcount : D.boundaryCount q.root≤WP.V5.Stage1.JointTopology.eulerCap A+2 := by omega
  have hx (e : Fin q.catalogue.card) : sourceEdgeLengths B hc l kappa e≤W := by
    have hm : sourceCurve B hc l kappa e∈q.catalogue :=
      (sourceCurve_range B hc l q.catalogue _).mpr ⟨e,rfl⟩
    exact (B.curves.mem_short W _).mp (hh.1 hm)
  have hside (i : Fin (D.boundaryCount q.root)) :
      D.boundaryLengths (sourceEdgeLengths B hc l kappa) q.root i≤W := by
    unfold MulticurveCutData.boundaryLengths
    cases (Fintype.equivFin (D.Boundary q.root)).symm i with
    | inl _ => exact hW
    | inr e => exact hx e.val.1
  change boundaryLength (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary≤_
  unfold boundaryLength
  change (∑j,sourceBoundaryPeriods B hc l kappa hi hS hD beta q.root j)≤_
  rw [←sourcePerimeter_eq B hc l kappa hi hS hD beta q.root]
  calc
    _ ≤ ∑_i : Fin (D.boundaryCount q.root),W := Finset.sum_le_sum (fun i _=>hside i)
    _ = (D.boundaryCount q.root : ℝ)*W := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hW

end WP.V5.Stage1.BoundedRecord
