import Papers.WP.Proof.Geometry.ActualCutFillingCarrier.Carrier
import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords

/-! OWN single-primitive FullFilling inverse on the SAME preassigned TRUE
star record. All-edge incidence is retained: remote outside cuts cannot
be erased by merely identifying one root's physical image. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.FillingCarrierRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutFullSupport
open WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- ONE actually constructed support creator precedes all original star
records. A FullFilling primitive in the literal root piece produces the
unique ORIGINAL carrier whose actual complete rooted record is that SAME q. -/
theorem exists_fullFilling_record_inverse
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) :
    ∃SP:SupportingPieceClassics B hc,∀q:StarRecord B hc l beta,
      (∃alpha:(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.curves.Primitive,
        FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model
          (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary alpha) →
      ∃!Y:CarrierImage B hc SP,carrierRecord B hc l beta SP Y=q :=by
  obtain ⟨SP,hSP⟩:=WP.V5.CutFillingCarrier.exists_sourcePiece_fullFilling_carrier_images W0 B hc h l
  refine ⟨SP,?_⟩
  rintro q ⟨alpha,hFill⟩
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let FN:=MarkedCut.orderedCut l.group kappa
  let hSN:=MarkedCut.orderedCut_simple l.group kappa hS
  let hDN:=MarkedCut.orderedCut_disjoint l.group kappa hD
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  have hz:z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  obtain ⟨Y,hY⟩:=hSP FN hSN hDN z hz alpha hFill
  have hYP:(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point ''
      intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model=Y.val:=hY.symm
  have hcat:=normalized_catalogue B hc l SP Y
    (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root)
    (pieceAt_region B hc l kappa hi hS hD beta q.root)
    (pieceAt_boundaryData B hc l kappa hi hS hD beta q.root) hYP
  have hCode:carrierCode B hc l beta SP Y=recordCode B hc l q.catalogue q.simple q.disjoint beta q.root:=by
    apply code_eq_of_image_eq B hc l
    · exact hcat.trans (record_catalogue B hc l q.catalogue q.simple q.disjoint beta q.root q.allIncident)
    · rw [codeImage_carrierCode,record_code_image]
      exact hYP.symm
    · rw [codeImage_carrierCode,←normalized_image B hc l SP Y]
      exact normalized_nonempty B hc l SP Y
  have hRecord:carrierRecord B hc l beta SP Y=q:=starRawCode_injective B hc l beta hCode
  exact ⟨Y,hRecord,fun Z hZ=>carrierRecord_injective B hc l beta SP (hZ.trans hRecord.symm)⟩

end WP.V5.FillingCarrierRecord
