import Papers.WP.Proof.Geometry.ActualSupportMinimality.Avoidance
import Papers.WP.Proof.Geometry.ActualCarrierWall.Source
import Papers.WP.Proof.Geometry.ActualCoreInterior.Source
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SupportMinimal
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

include hc l hz

/-- The literal projected carrier hull interior lies in EVERY actual open
set containing the original carrier whose frontier is a finite union of
original geodesics. This is own image-minimality, proved via actual cut
convexity; no intrinsic model/orientation/support field is assumed. -/
theorem projected_hull_subset_of_finite_geodesic_frontier (F : Finset B.curves.Primitive)
    (U : Set B.surface.Point) (hU : IsOpen U) (hfrontier : frontier U = carrier B F)
    (hcont : carrier B s ⊆ U) :
    B.surface.project '' interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z)) ⊆ U := by
  let G := PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F
  have hpre : upstairsCut l.group G = B.surface.project ⁻¹' frontier U := by
    rw [hfrontier]
    exact CarrierWall.mapped_upstairs_eq_original B hc l F
  have hPCopen : CarrierHull.liftedPathCarrier B s z ⊆ cutOpen l.group G := by
    intro x hx
    have hxu : B.surface.project x ∈ U := hcont hx.target_mem
    change x ∉ upstairsCut l.group G
    rw [hpre]
    intro hxf
    have hxi : B.surface.project x ∈ interior U := by rw [hU.interior_eq]; exact hxu
    exact disjoint_interior_frontier.le_bot ⟨hxi, hxf⟩
  have hzPC : z ∈ CarrierHull.liftedPathCarrier B s z := JoinedIn.refl hz
  have hzOpen : z ∈ cutOpen l.group G := hPCopen hzPC
  have hconnPC : IsPreconnected (CarrierHull.liftedPathCarrier B s z) :=
    (isPathConnected_pathComponentIn (F := B.surface.project ⁻¹' carrier B s) hz).isConnected.isPreconnected
  have hPCcomp : CarrierHull.liftedPathCarrier B s z ⊆ cutComponent l.group G z :=
    hconnPC.subset_connectedComponentIn hzPC hPCopen
  have hH : closedGeodesicHull (CarrierHull.liftedPathCarrier B s z) ⊆ pieceDomain l.group G z :=
    CoreCover.hull_minimal _ _ (pieceDomain_closed l.group G z)
      (pieceDomain_geodesicallyConvex l.group G z) (hPCcomp.trans subset_closure)
  have hI : interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z)) ⊆ cutComponent l.group G z := by
    have hi := interior_mono hH
    rw [pieceDomain_interior_eq_component l.group G z hzOpen] at hi
    exact hi
  have hVconn : IsPreconnected (B.surface.project '' cutComponent l.group G z) :=
    isPreconnected_connectedComponentIn.image B.surface.project
      (CoreInterior.source_projection_continuous B.surface hc l).continuousOn
  have hVavoid : Disjoint (B.surface.project '' cutComponent l.group G z) (frontier U) := by
    rw [Set.disjoint_left]
    rintro p ⟨x, hx, rfl⟩ hp
    have hxOpen := cutComponent_subset l.group G z hx
    change x ∉ upstairsCut l.group G at hxOpen
    apply hxOpen
    rw [hpre]
    exact hp
  have hVmeet : ((B.surface.project '' cutComponent l.group G z) ∩ U).Nonempty :=
    ⟨B.surface.project z, ⟨z, mem_cutComponent l.group G z hzOpen, rfl⟩, hcont hz⟩
  have hVU := preconnected_subset_of_avoids_frontier _ U hVconn hU hVavoid hVmeet
  rintro p ⟨x, hx, rfl⟩
  exact hVU ⟨x, hI hx, rfl⟩

end WP.V5.Stage1.SupportMinimal
