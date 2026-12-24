import Papers.WP.Proof.Local.BoundedCarrierCodes.Active
import Papers.WP.Proof.Local.ActualCutFullSupport.Records

/-! Every PREASSIGNED true star record with nonzero actual NN fibre has
an ORIGINAL carrier inverse in the finite short-boundary pool. Its actual
catalogue and component are recovered, not replaced by an alternate cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation WP.V5.Local.WordLines WP.V5.Local.JointSupport
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutFullSupport WP.V5.CutCoreDictionary
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutComponentFamily WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance recordDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance recordFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset B.curves.Primitive) (hs:∀c∈F,SimpleTrace B c)
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d))
  {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (SP:SupportingPieceClassics B hc)
  (c:Fin (recordDescriptor B hc l F hs hd beta).components)
  (hstar:∀e:Fin F.card,∃b:Fin 2,(recordDescriptor B hc l F hs hd beta).edgeVertex (e,b)=c)
local notation "kappa"=>nativeEdges B hc l F
local notation "hi"=>nativeEdges_injective B hc l F
local notation "hS"=>nativeEdges_simple B hc l F hs
local notation "hD"=>nativeEdges_disjoint B hc l F hd
local notation "FN"=>MarkedCut.orderedCut l.group kappa
local notation "hSN"=>MarkedCut.orderedCut_simple l.group kappa hS
local notation "hDN"=>MarkedCut.orderedCut_disjoint l.group kappa hD
local notation "zc"=>componentPoint B hc l kappa hi hS hD beta c
local notation "hzc"=>GlobalFactory.lift_mem l.group FN _
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "HN"=>actual_regularity (sourceGroup B.surface h) l FN zc HF hSN hDN hzc
local notation "HC"=>nativeCut_source_core B hc h l FN hSN hDN zc hzc
local notation "HI"=>pieceDomain_interior_nonempty l.group FN zc hzc
local notation "Gamma"=>sourceCoreGroup (recordSurface B hc l F hs hd beta c) HN HC HI

include hstar in
/-- The literal nonzero actual fibre supplies both the SAME original carrier
and its true bounded recording pool. Its real frame window produces the
shortness bound; no perimeter/box/coverage result is an added premise. -/
theorem nonzero_record_unique_short_carrier (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (hn:actualFibre R j f Gamma≠0) :
    ∃!Y:ShortCarrier B hc l SP (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      carrierCode B hc l beta SP Y.val=recordCode B hc l F hs hd beta c := by
  obtain ⟨Y,hY⟩:=native_nn_nonzero_has_short_carrier B hc h l SP FN hSN hDN zc hzc R hR j f hf hn
  have hYP:(recordPiece B hc l F hs hd beta c).point ''
      intrinsicInterior (recordPiece B hc l F hs hd beta c).model=Y.val.val:=
    (record_piece_native_image B hc l F hs hd beta c).trans
      ((WP.V5.PreassignedCut.sourceImage_eq B hc l FN zc).symm.trans hY.symm)
  have hcat:=normalized_catalogue B hc l SP Y.val (recordPiece B hc l F hs hd beta c)
    (pieceAt_region B hc l kappa hi hS hD beta c)
    (pieceAt_boundaryData B hc l kappa hi hS hD beta c) hYP
  have hCode:carrierCode B hc l beta SP Y.val=recordCode B hc l F hs hd beta c:=by
    apply code_eq_of_image_eq B hc l
    · exact hcat.trans (record_catalogue B hc l F hs hd beta c hstar)
    · rw [codeImage_carrierCode,record_code_image]
      exact hYP.symm
    · rw [codeImage_carrierCode,←normalized_image B hc l SP Y.val]
      exact normalized_nonempty B hc l SP Y.val
  refine ⟨Y,hCode,?_⟩
  intro Z hZ
  apply Subtype.ext
  exact carrierCode_injective B hc l beta SP (hZ.trans hCode.symm)

include SP hstar in
theorem nonzero_record_in_finite_rooted_pool (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (hn:actualFibre R j f Gamma≠0) :
    ∃q:BoundedRootedCode B hc l (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      rawCode B hc l _ q=recordCode B hc l F hs hd beta c := by
  obtain ⟨Y,hCode,_⟩:=nonzero_record_unique_short_carrier B hc h l F hs hd beta SP c hstar R hR j f hf hn
  exact ⟨shortCarrierCode B hc l beta SP _ Y,
    (rawCode_shortCarrierCode B hc l beta SP _ Y).trans hCode⟩

end WP.V5.BoundedCodes
