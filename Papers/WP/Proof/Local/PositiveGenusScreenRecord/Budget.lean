import Papers.WP.Proof.Local.PositiveGenusStarCount.Index
import Papers.WP.Proof.Local.JointCarrierTopology.Euler

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Local.ScreenRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.PositiveStarCount WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CarrierCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.JointTopology
open WP.Geometry.HyperbolicCusps WP.Critical
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc) (Y : CarrierImage B hc SP)

/-- The actual rooted cut has exactly the measure of ANY genuine normal
realization of this SAME physical carrier. No genus equality is inferred. -/
theorem carrier_record_area_eq_realization (Q : IntrinsicPiece B)
    (QD : IntrinsicRegionData B Q) (hY : Q.point '' intrinsicInterior Q.model=Y.val) :
    (recordPiece B hc l (carrierRecord B hc l beta SP Y).catalogue
      (carrierRecord B hc l beta SP Y).simple (carrierRecord B hc l beta SP Y).disjoint beta
      (carrierRecord B hc l beta SP Y).root).model.surface.area univ=Q.model.surface.area univ := by
  let q:=carrierRecord B hc l beta SP Y
  have he : (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point ''
      intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model=Y.val:=
    (selectedRoot_image B hc l beta SP Y).symm.trans (normalized_image B hc l SP Y)
  have ha:=(pieceAt_region B hc l (nativeEdges B hc l q.catalogue)
    (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root).area_image
  exact ha.symm.trans ((congrArg B.surface.area (he.trans hY.symm)).trans QD.area_image)

/-- All normalized record budgets come from a SAME-image area/perimeter
producer. Area controls topology through GB, never through perimeter. -/
theorem carrier_record_bounds_of_realization (Q : IntrinsicPiece B)
    (QD : IntrinsicRegionData B Q) (QB : IntrinsicBoundaryData B Q)
    (hY : Q.point '' intrinsicInterior Q.model=Y.val) (A W : ℝ)
    (hA : Q.model.surface.area univ≤ENNReal.ofReal A)
    (hW : boundaryLength Q.boundary≤W) :
    let q:=carrierRecord B hc l beta SP Y
    q.catalogue.card≤eulerCap A+2 ∧ q.catalogue⊆B.curves.short W ∧
      (starDescriptor B hc l beta q).genus q.root≤eulerCap A+2 ∧
      CutGraphData.cuspCount (starDescriptor B hc l beta q) q.root≤eulerCap A+2 := by
  let q:=carrierRecord B hc l beta SP Y
  have hshort:q.catalogue⊆B.curves.short W:=
    normalized_catalogue_short_of_perimeter B hc l SP W Y Q QD QB hY hW
  have hcat : q.catalogue=boundaryCatalogue B Q:=normalized_catalogue B hc l SP Y Q QD QB hY
  have hQ:=topology_bounds_of_physical_area Q.model A hA
  have hcard:q.catalogue.card≤eulerCap A+2:=by
    rw [hcat]
    exact (Finset.card_image_le).trans (by simpa only [Finset.card_univ,Fintype.card_fin] using hQ.2.2.2.2.2)
  let RP:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  have hRP : RP.model.surface.area univ≤ENNReal.ofReal A:=
    (carrier_record_area_eq_realization B hc l beta SP Y Q QD hY).le.trans hA
  have ht:=topology_bounds_of_physical_area RP.model A hRP
  have hg : (starDescriptor B hc l beta q).genus q.root≤eulerCap A+2:=ht.2.2.2.1
  have hcu : CutGraphData.cuspCount (starDescriptor B hc l beta q) q.root≤eulerCap A+2:=
    (pieceAt_cusps B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue)
      (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint)
      beta q.root) ▸ ht.2.2.2.2.1
  exact ⟨hcard,hshort,hg,hcu⟩

end WP.V5.Local.ScreenRecord
