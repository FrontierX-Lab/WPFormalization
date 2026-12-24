import Papers.WP.Proof.Local.DisjointPairTemplate.Eligible
import Papers.WP.Proof.Local.PairCutCover.Encoding
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Profiles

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
open WP.V5.Stage1.RootedCutCover
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (P Q : SupportingPieceClassics B hc)

/-- Every actual bounded disjoint carrier pair lies in a genuinely valid
finite two-root template of its SAME literal common cut. All individual
root genus/cusp values and original ordered incidence data are retained;
no orbit/WP identification is presumed by this finite geometric cover. -/
theorem bounded_disjoint_actual_cut_has_valid_template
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
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta (roots 1)).model ∧
      F.card≤2*(JointTopology.eulerCap A+2) ∧ D.components≤2*(JointTopology.eulerCap A+2)+1 ∧
      ∃t : PairCutCover.PairTemplate F.card (JointTopology.eulerCap A),t.Valid ∧
        t.vertices=D.components ∧ HEq t.skeleton (rawSkeleton D) ∧
        HEq t.roots (fun i=>(rawRealization D).vertices (roots i)) ∧
        (∀i,t.genus i=D.genus (roots i)) ∧
        ∀i,t.cusps i=WP.Critical.cutCuspHistogram (rawRealization D).cusps
          ((rawRealization D).vertices (roots i)):=by
  let F:=boundaryCatalogue B (normalizedPiece B hc l P Y.val)∪boundaryCatalogue B (normalizedPiece B hc l Q Z.val)
  let kappa:=nativeEdges B hc l F
  let hi:=nativeEdges_injective B hc l F
  let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y.val Z.val)
  let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
    disjoint_carrier_union_catalogue_disjoint B hc l P Q Y.val Z.val hYZ a b ha hb hab)
  let D:=cutData B hc l kappa hi hs hd beta
  obtain ⟨roots,he,hY,hZ⟩:=bounded_disjoint_carriers_are_eligible_children B hc l beta P Q A W Y Z hYZ
  have hconn:=cut_connected B hc l kappa hi hs hd beta
  have hstable:=cut_stable B hc l kappa hi hs hd beta
  let t:=PairCutCover.encode D roots he hconn (rawRealization D)
  refine ⟨roots,he,hY,hZ,PairCutCover.eligible_edge_bound D roots he,
    PairCutCover.eligible_component_bound D roots he hconn,t,
    PairCutCover.encode_valid D roots he hconn (rawRealization D) hstable,rfl,HEq.rfl,HEq.rfl,?_,?_⟩
  · intro i
    exact (rawRealization D).isomorphism.genus_eq (roots i)
  · intro i
    rfl

end WP.V5.Stage1.DisjointTemplate
