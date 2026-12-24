import Papers.WP.Proof.Local.ActualFillingCarrierRecord.Orbital
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Perimeter

/-! The original all-repetition orbital value has a genuine finite
recording pool: a contributing primitive has length <=T, and its actual
support's WHOLE surviving boundary has perimeter <=2T. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.FillingCarrierRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.PrimitiveNetwork
open WP.V5.BoundedCodes WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- Exact SAME record, original carrier and true 2T finite pool. There is
no final shortness/count/perimeter assumption; all real T and tests f remain. -/
theorem exists_nonzero_orbital_unique_short_carrier
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) :
    ∃SP:SupportingPieceClassics B hc,∀q:StarRecord B hc l beta,∀(f:ℝ→ℝ)(T:ℝ),
      let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      (∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))≠0 →
      ∃!Y:ShortCarrier B hc l SP (2*T),carrierRecord B hc l beta SP Y.val=q :=by
  obtain ⟨SP,hSP⟩:=exists_fullFilling_record_inverse W0 B hc h l beta
  refine ⟨SP,?_⟩
  intro q f T
  dsimp only
  intro hsum
  obtain ⟨alpha,ha,_⟩:=Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hFill:FullFilling (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).boundary alpha:=
    (Finset.mem_filter.mp ha).2
  obtain ⟨Y,hRecord,hUnique⟩:=hSP q ⟨alpha,hFill⟩
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let FN:=MarkedCut.orderedCut l.group kappa
  let hSN:=MarkedCut.orderedCut_simple l.group kappa hS
  let hDN:=MarkedCut.orderedCut_disjoint l.group kappa hD
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  have hz:z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  obtain ⟨hNS,_hInterior,hMin⟩:=WP.V5.CutFillingCarrier.sourcePiece_fullFilling_carrier W0 B hc h l FN hSN hDN z hz alpha hFill
  let gamma:=Q.primitiveProjection alpha
  let M:=actualNonsimpleSupport B hc l gamma hNS
  have hYP:Q.point '' intrinsicInterior Q.model=Y.val:=by
    have he:=congrArg (starRawCode B hc l beta) hRecord
    change carrierCode B hc l beta SP Y=recordCode B hc l q.catalogue q.simple q.disjoint beta q.root at he
    rw [←record_code_image,←he,codeImage_carrierCode]
  have hMY:M.piece.point '' intrinsicInterior M.piece.model=Y.val:=by
    apply Subset.antisymm
    · rw [←hYP]
      apply M.minimal Q (pieceAt_region B hc l kappa hi hS hD beta q.root)
        (pieceAt_boundaryData B hc l kappa hi hS hD beta q.root)
      intro delta hd0
      have he:delta=gamma:=Finset.mem_singleton.mp hd0
      subst delta
      exact hMin.1
    · rw [←hYP]
      exact hMin.2 M.piece M.region M.boundary (M.contains gamma (Finset.mem_singleton_self gamma))
  have hLen:B.curves.length gamma≤T:=by
    rw [Q.length_preserved alpha]
    exact (Q.model.curves.mem_short T alpha).mp (Finset.mem_filter.mp ha).1
  have hW:boundaryLength M.piece.boundary≤2*T:=
    (actualNonsimpleSupport_boundaryLength_le B hc l gamma hNS).trans
      (mul_le_mul_of_nonneg_left hLen (by norm_num))
  have hShort:boundaryCatalogue B (normalizedPiece B hc l SP Y)⊆B.curves.short (2*T):=
    normalized_catalogue_short_of_perimeter B hc l SP (2*T) Y M.piece M.region M.boundary hMY hW
  refine ⟨⟨Y,hShort⟩,hRecord,?_⟩
  intro Z hZ
  exact Subtype.ext (hUnique Z.val hZ)

end WP.V5.FillingCarrierRecord
