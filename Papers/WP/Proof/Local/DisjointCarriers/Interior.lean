import Papers.WP.Proof.Local.RecordSheet.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.DisjointCarriers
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

/-- Exact projection of the TRUE preassigned record's upstairs interior
onto the ORIGINAL physical carrier interior. -/
theorem actual_record_interior_projection (Y : CarrierImage B hc SP) :
    let q:=carrierRecord B hc l beta SP Y
    B.surface.project '' interior
      (recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root).domain=Y.val:=by
  let q:=carrierRecord B hc l beta SP Y
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hs:=nativeEdges_simple B hc l q.catalogue q.simple
  let hd:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F:=MarkedCut.orderedCut l.group kappa
  let z:=componentPoint B hc l kappa hi hs hd beta q.root
  have hz : z∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F _
  change B.surface.project '' interior (pieceDomain l.group F z)=Y.val
  rw [pieceDomain_interior_eq_component l.group F z hz]
  exact (sourceImage_eq B hc l F z).symm.trans
    (RecordSheet.actual_carrier_record_source_image B hc l beta SP Y)

/-- Physical disjointness forces disjoint upstairs interiors for EVERY
original SL deck translate, not merely for selected reference lifts. -/
theorem actual_record_interiors_all_deck_disjoint (Y Z : CarrierImage B hc SP)
    (hYZ : Disjoint Y.val Z.val) (d : l.group) :
    let q:=carrierRecord B hc l beta SP Y
    let r:=carrierRecord B hc l beta SP Z
    Disjoint
      (interior (recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root).domain)
      ((fun x : ℍ=>d•x) '' interior
        (recordSurface B hc l r.catalogue r.simple r.disjoint beta r.root).domain):=by
  apply disjoint_left.mpr
  intro x hxY hxZ
  obtain ⟨y,hy,rfl⟩:=hxZ
  have hp : B.surface.project (d•y)=B.surface.project y:=by
    rw [←CoherentLift.sourceIsometry_projection B.surface hc l (d•y),OrbitSurface.projection_smul,
      CoherentLift.sourceIsometry_projection]
  have hyY : B.surface.project y∈Y.val:=by
    rw [←actual_record_interior_projection B hc l beta SP Y]
    exact hp ▸ mem_image_of_mem B.surface.project hxY
  have hyZ : B.surface.project y∈Z.val:=by
    rw [←actual_record_interior_projection B hc l beta SP Z]
    exact mem_image_of_mem B.surface.project hy
  exact disjoint_left.mp hYZ hyY hyZ

end WP.V5.Stage1.DisjointCarriers
