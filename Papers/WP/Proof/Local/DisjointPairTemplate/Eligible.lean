import Papers.WP.Proof.Local.DisjointCarriers.Incidences
import Papers.WP.Proof.Local.PairCutCover.Bounds

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.DisjointTemplate
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.CutSimplicity
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (P Q : SupportingPieceClassics B hc)

/-- TWO ORIGINAL area/perimeter-bounded disjoint physical carriers produce
ALL the true eligibility conditions in their SAME boundary-union cut.
The ordered roots are distinct, individually capped by actual physical
area, and cover every original edge including loops and shared seams. -/
theorem bounded_disjoint_carriers_are_eligible_children
    (A W : ℝ) (Y : PhysicalBoundedCarrier B hc P A W)
    (Z : PhysicalBoundedCarrier B hc Q A W) (hYZ : Disjoint Y.val.val Z.val.val) :
    let F:=boundaryCatalogue B (normalizedPiece B hc l P Y.val)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z.val)
    let kappa:=nativeEdges B hc l F
    let hi:=nativeEdges_injective B hc l F
    let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y.val Z.val)
    let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
      disjoint_carrier_union_catalogue_disjoint B hc l P Q Y.val Z.val hYZ a b ha hb hab)
    let D:=cutData B hc l kappa hi hs hd beta
    ∃roots : Fin 2→Fin D.components,PairCutCover.Eligible D (JointTopology.eulerCap A) roots ∧
      Y.val.val=(pieceAt B hc l kappa hi hs hd beta (roots 0)).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta (roots 0)).model ∧
      Z.val.val=(pieceAt B hc l kappa hi hs hd beta (roots 1)).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta (roots 1)).model:=by
  let F:=boundaryCatalogue B (normalizedPiece B hc l P Y.val)∪boundaryCatalogue B (normalizedPiece B hc l Q Z.val)
  let kappa:=nativeEdges B hc l F
  let hi:=nativeEdges_injective B hc l F
  let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y.val Z.val)
  let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
    disjoint_carrier_union_catalogue_disjoint B hc l P Q Y.val Z.val hYZ a b ha hb hab)
  let D:=cutData B hc l kappa hi hs hd beta
  obtain ⟨c,d,hcd,hY,hZ,hcover⟩:=disjoint_carriers_actual_children_cover_all_edges B hc l beta P Q Y.val Z.val hYZ
  let roots : Fin 2→Fin D.components:=![c,d]
  have hroots : Function.Injective roots:=by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [roots]
  have hcapY:=actual_child_cap_of_physical_budget B hc l beta P A W Y kappa hi hs hd c hY
  have hcapZ:=actual_child_cap_of_physical_budget B hc l beta Q A W Z kappa hi hs hd d hZ
  refine ⟨roots,⟨hroots,?_,?_⟩,hY,hZ⟩
  · intro i
    fin_cases i
    · exact hcapY
    · exact hcapZ
  · intro e
    obtain ⟨b,hbc|hbd⟩:=hcover e
    · exact ⟨b,0,hbc⟩
    · exact ⟨b,1,hbd⟩

include beta in
/-- The literal common boundary cut has a uniform ORIGINAL order bound.
This is actual two-carrier geometry feeding the existing finite skeleton
cover, not a hypothesized eligible-cut or result field. -/
theorem bounded_disjoint_union_cut_edge_bound
    (A W : ℝ) (Y : PhysicalBoundedCarrier B hc P A W)
    (Z : PhysicalBoundedCarrier B hc Q A W) (hYZ : Disjoint Y.val.val Z.val.val) :
    (boundaryCatalogue B (normalizedPiece B hc l P Y.val)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z.val)).card≤2*(JointTopology.eulerCap A+2):=by
  obtain ⟨roots,he,_hY,_hZ⟩:=bounded_disjoint_carriers_are_eligible_children B hc l beta P Q A W Y Z hYZ
  exact PairCutCover.eligible_edge_bound _ roots he

end WP.V5.Stage1.DisjointTemplate
