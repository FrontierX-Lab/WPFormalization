import Papers.WP.Proof.Local.RecordTwoRootUnfolding.Subgroup
import Papers.WP.Proof.Local.TwoRootCosetAdjustment.Representative
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance
import Papers.WP.Proof.Local.FiberLocalization.Radius

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.OverlapCover
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.FiberLocalization
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.CoreMarking
open WP.V5.Stage1.CoherentLift WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- Given the actual transport supplied by Ambient, its literal coset
representative gives a genuine primitive ordered record tuple, preserving
the same actual root collar and original tuple reconstruction. This is an
INTERMEDIATE consumer, not an externally assumed overlap/coverage field. -/
theorem actual_record_literal_coset_tuple_of_transport {j : ℕ}
    (Y : CarrierImage B hc SP) (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (x : ℍ) (R rho : ℝ) (d : sourceDeck B.surface)
    (hWindow : ∀i,dist x ((a.val i : PSL2)•x)≤R)
    (hPrim : let q:=carrierRecord B hc l beta SP Y
      let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
      ∀i,IsPrimitiveIn (sourceDeck S) ((d : PSL2)⁻¹*(a.val i : PSL2)*(d : PSL2)))
    (hRoot : let q:=carrierRecord B hc l beta SP Y
      let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
      infDist ((d : PSL2)⁻¹•x) S.domain≤rho) :
    let Gamma:=sourceGroup B.surface h
    let H:=RecordProduct.recordSubgroup B hc h l beta SP Y
    let q0:=carrierRecord B hc l beta SP Y
    let S:=recordSurface B hc l q0.catalogue q0.simple q0.disjoint beta q0.root
    let K:=(starGroup B hc l beta h (carrierRecord B hc l beta SP Y)).val
    ∃q : Deck Gamma⧸H,∃u : PrimitiveDeckTuple K j,
      (∀i,(u.val i : PSL2)=(q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2)) ∧
      (∀i,(a.val i : PSL2)=(q.out : PSL2)*(u.val i : PSL2)*(q.out : PSL2)⁻¹) ∧
      infDist ((q.out : PSL2)⁻¹•x) S.domain≤rho ∧
      ∀i,dist ((q.out : PSL2)⁻¹•x) ((u.val i : PSL2)•((q.out : PSL2)⁻¹•x))≤R :=by
  let Gamma:=sourceGroup B.surface h
  let H:=RecordProduct.recordSubgroup B hc h l beta SP Y
  let q0:=carrierRecord B hc l beta SP Y
  let S:=recordSurface B hc l q0.catalogue q0.simple q0.disjoint beta q0.root
  let K:=(starGroup B hc l beta h (carrierRecord B hc l beta SP Y)).val
  have hGroup : subgroupPSL Gamma H=sourceDeck S:=RecordProduct.recordSubgroup_group B hc h l beta SP Y
  have hInv (k : H) : ((k : Deck Gamma) : PSL2)•S.domain=S.domain:=by
    have hi:=source_core_invariant S (subgroupSurface Gamma H) hGroup.symm
    simpa only [subgroupDeckEquiv_val] using hi (subgroupDeckEquiv Gamma H k)
  let dG : Deck Gamma:=⟨(d : PSL2),by simpa only [Gamma,sourceGroup,SubgroupState.group] using d.property⟩
  have hp : ∀i,IsPrimitiveIn (subgroupPSL Gamma H) ((dG : PSL2)⁻¹*(a.val i : PSL2)*(dG : PSL2)):=by
    rw [hGroup]
    exact hPrim
  have hi : Function.Injective (fun i=>(a.val i : PSL2)):=Subtype.val_injective.comp a.property.1
  obtain ⟨hP,hI,hR,hW,hRec⟩:=CosetAdjustment.actual_coset_representative_adjustment Gamma H S.domain hInv dG
    (fun i=>(a.val i : PSL2)) hp hi x R rho hWindow hRoot
  let q : Deck Gamma⧸H:=QuotientGroup.mk dG
  have hPK (i : Fin j) : IsPrimitiveIn K.val.group ((q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2)):=by
    change IsPrimitiveIn (sourceDeck S) _
    rw [←hGroup]
    exact hP i
  let f : Fin j→Deck K:=fun i=>
    ⟨(q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2),(hPK i).1⟩
  let u : PrimitiveDeckTuple K j:=⟨f,by
    constructor
    · intro i k he
      exact hI (congrArg (fun b : Deck K=>(b : PSL2)) he)
    · intro i
      exact hPK i⟩
  exact ⟨q,u,(fun _=>rfl),hRec,hR,hW⟩

end WP.V5.Stage1.OverlapCover
