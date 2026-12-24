import Papers.WP.Proof.Local.RecordSheet.Transport
import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.RecordSheet
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.PreassignedCut
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- The exact ORIGINAL carrier image is the physical image of its
preassigned true-cut record, not merely an arbitrary equal-area model. -/
theorem actual_carrier_record_source_image (Y : CarrierImage B hc SP) :
    let q:=carrierRecord B hc l beta SP Y
    sourceImage B hc l (MarkedCut.orderedCut l.group (nativeEdges B hc l q.catalogue))
      (componentPoint B hc l (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue)
        (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint)
        beta q.root)=Y.val :=by
  let q:=carrierRecord B hc l beta SP Y
  have hCode : recordCode B hc l q.catalogue q.simple q.disjoint beta q.root=
      carrierCode B hc l beta SP Y:=rfl
  have hImage : (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).point ''
      intrinsicInterior (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model=Y.val:=by
    have he:=record_code_image B hc l q.catalogue q.simple q.disjoint beta q.root
    rw [hCode,codeImage_carrierCode] at he
    exact he.symm
  exact (PreassignedCut.sourceImage_eq B hc l _ _).trans
    ((record_piece_native_image B hc l q.catalogue q.simple q.disjoint beta q.root).symm.trans hImage)

/-- An arbitrary actual lift of an ORIGINAL carrier selects ONE genuine
original SL deck translate of the SAME preassigned record's closed domain.
This is the required physical sheet dictionary, not same-image→isometry. -/
theorem actual_carrier_record_closed_sheet (Y : CarrierImage B hc SP) (y : ℍ)
    (hy : B.surface.project y∈Y.val) :
    let q:=carrierRecord B hc l beta SP Y
    let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
    ∃d : l.group,(fun x : ℍ=>d•x) '' S.domain=
      closure (connectedComponentIn (B.surface.project ⁻¹' Y.val) y) :=by
  let q:=carrierRecord B hc l beta SP Y
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F:=MarkedCut.orderedCut l.group kappa
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  have hImage : sourceImage B hc l F z=Y.val:=actual_carrier_record_source_image B hc l beta SP Y
  obtain ⟨d,hd⟩:=actual_image_closed_sheet_is_deck_translate B hc l F z y (hImage.symm ▸ hy)
  refine ⟨d,?_⟩
  change (fun x : ℍ=>d•x) '' pieceDomain l.group F z=_
  simpa only [hImage] using hd

/-- ONE actual SL deck transporter simultaneously identifies the original
physical sheet and its FULL effective record group by conjugation. No
membership decoder or normalizer/group dictionary is an added field. -/
theorem actual_carrier_record_sheet_and_group (h : DeckRegularity B.surface)
    (Y : CarrierImage B hc SP) (y : ℍ) (hy : B.surface.project y∈Y.val) :
    let q:=carrierRecord B hc l beta SP Y
    let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
    ∃d : l.group,
      (fun x : ℍ=>d•x) '' S.domain=
        closure (connectedComponentIn (B.surface.project ⁻¹' Y.val) y) ∧
      ∀a : l.group,
        a • connectedComponentIn (B.surface.project ⁻¹' Y.val) y=
          connectedComponentIn (B.surface.project ⁻¹' Y.val) y ↔
        (l.equivalence (d⁻¹*a*d) : PSL2)∈sourceDeck S :=by
  let q:=carrierRecord B hc l beta SP Y
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F:=MarkedCut.orderedCut l.group kappa
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  have hz : z∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F _
  let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
  have hImage : sourceImage B hc l F z=Y.val:=actual_carrier_record_source_image B hc l beta SP Y
  have hDeck : sourceDeck S=(ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z).val.group:=
    ActualCutFibre.actual_sourceDeck (sourceGroup B.surface h) l F z
      (source_lift_finite_area B.surface hc l)
      (MarkedCut.orderedCut_simple l.group kappa hS) (MarkedCut.orderedCut_disjoint l.group kappa hD) hz
  have hMem (a : l.group) : (l.equivalence a : PSL2)∈sourceDeck S ↔ a∈pieceStabilizer l.group F z:=by
    rw [hDeck]
    change (l.equivalence a : PSL2)∈CosetUnfolding.subgroupPSL (sourceGroup B.surface h)
      (ActualCutFibre.cutStabilizer (sourceGroup B.surface h) l F z) ↔ _
    constructor
    · intro ha
      obtain ⟨b,hb,he⟩:=Subgroup.mem_map.mp ha
      have hbEq : b=l.equivalence a:=Subtype.ext he
      exact (ActualCutFibre.cutStabilizer_mem (sourceGroup B.surface h) l F z a).mp (hbEq ▸ hb)
    · intro ha
      exact Subgroup.mem_map.mpr ⟨l.equivalence a,
        (ActualCutFibre.cutStabilizer_mem (sourceGroup B.surface h) l F z a).mpr ha,rfl⟩
  obtain ⟨d,hComp,hStab⟩:=actual_image_component_stabilizer B hc l F z y (hImage.symm ▸ hy)
  have hCompY : (fun x : ℍ=>d•x) '' cutComponent l.group F z=
      connectedComponentIn (B.surface.project ⁻¹' Y.val) y:=by simpa only [hImage] using hComp
  refine ⟨d,?_,?_⟩
  · change (fun x : ℍ=>d•x) '' closure (cutComponent l.group F z)=_
    exact ((IsometryEquiv.constSMul (d : SL(2,ℝ))).toHomeomorph.image_closure _).trans
      (congrArg closure hCompY)
  · intro a
    simpa only [hImage] using (hStab a).trans (hMem (d⁻¹*a*d)).symm

end WP.V5.Stage1.RecordSheet
