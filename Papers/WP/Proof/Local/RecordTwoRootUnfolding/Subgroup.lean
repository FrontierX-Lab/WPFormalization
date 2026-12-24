import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.RecordProduct
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)

/-- The original ambient subgroup of the PREASSIGNED actual finite cut.
This names the existing cutStabilizer, not a new group with desired data. -/
def recordSubgroup (Y : CarrierImage B hc SP) : Subgroup (Deck (sourceGroup B.surface h)) :=
  let q:=carrierRecord B hc l beta SP Y
  let kappa:=nativeEdges B hc l q.catalogue
  ActualCutFibre.cutStabilizer (sourceGroup B.surface h) l (MarkedCut.orderedCut l.group kappa)
    (componentPoint B hc l kappa (nativeEdges_injective B hc l q.catalogue)
      (nativeEdges_simple B hc l q.catalogue q.simple) (nativeEdges_disjoint B hc l q.catalogue q.disjoint)
      beta q.root)

/-- The SAME effective PSL subgroup is proved from the literal finite-cut
factory and original SL lift, retaining its whole original subgroup. -/
theorem recordSubgroup_group (Y : CarrierImage B hc SP) :
    CosetUnfolding.subgroupPSL (sourceGroup B.surface h) (recordSubgroup B hc h l beta SP Y)=
      (starGroup B hc l beta h (carrierRecord B hc l beta SP Y)).val.val.group :=by
  let q:=carrierRecord B hc l beta SP Y
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F:=MarkedCut.orderedCut l.group kappa
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  change (ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z).val.group=
    sourceDeck (recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root)
  exact (ActualCutFibre.actual_sourceDeck (sourceGroup B.surface h) l F z
    (source_lift_finite_area B.surface hc l) (MarkedCut.orderedCut_simple l.group kappa hS)
    (MarkedCut.orderedCut_disjoint l.group kappa hD) (GlobalFactory.lift_mem l.group F _)).symm

/-- Equality of the actual closed-subgroup states, not merely an arbitrary
isomorphism or measure-class identification. All frame/area definitions may
therefore be transported through this exact equality. -/
theorem recordSubgroup_surface (Y : CarrierImage B hc SP) :
    CosetUnfolding.subgroupSurface (sourceGroup B.surface h) (recordSubgroup B hc h l beta SP Y)=
      (starGroup B hc l beta h (carrierRecord B hc l beta SP Y)).val :=by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply SetLike.ext
  intro a
  exact Iff.of_eq (congrArg (fun K : Subgroup PSL2=>a∈K) (recordSubgroup_group B hc h l beta SP Y))

end WP.V5.Stage1.RecordProduct
