import Papers.WP.Proof.Local.ActualFillingCarrierRecord.Bounded

/-! Pure source-facing existence: the SAME literal actual root component
has a unique ORIGINAL physical CarrierImage, and its SAME preassigned
catalogue lies in the actual finite 2T curve pool. Chosen normalization
factories occur only in VALUE, not in this public TYPE. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.FillingCarrierRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- Clean full actual-source TYPE, with the original finite physical
AH formula, SAME component/image/catalogue, and no normalized-piece
factory/classical proof payload or shortness result in the premises. -/
theorem exists_actual_orbital_carrier_record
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
      (∃!Y:CarrierImage B hc SP,Y.val=P.point '' intrinsicInterior P.model) ∧
        q.catalogue⊆B.curves.short (2*T) :=by
  obtain ⟨SP,hSP⟩:=exists_nonzero_orbital_unique_short_carrier W0 B hc h l beta
  refine ⟨SP,?_⟩
  intro q f T
  dsimp only
  intro hsum
  obtain ⟨Y,hY,_hUnique⟩:=hSP q f T hsum
  have hImage:Y.val.val=(recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point ''
      intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model:=by
    have he:=congrArg (starRawCode B hc l beta) hY
    change carrierCode B hc l beta SP Y.val=recordCode B hc l q.catalogue q.simple q.disjoint beta q.root at he
    rw [←codeImage_carrierCode B hc l beta SP Y.val,he,record_code_image]
  have hCatalogue:(carrierRecord B hc l beta SP Y.val).catalogue=q.catalogue:=congrArg StarRecord.catalogue hY
  refine ⟨⟨Y.val,hImage,?_⟩,?_⟩
  · intro Z hZ
    exact Subtype.ext (hZ.trans hImage.symm)
  · exact hCatalogue ▸ Y.property

end WP.V5.FillingCarrierRecord
