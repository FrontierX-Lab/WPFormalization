import Papers.WP.Proof.Local.CarrierRootedCut.Edges
import Papers.WP.Proof.Local.ActualSlot.Frontier
import Papers.WP.Proof.Critical.ShortConfigurationRecordingRegionIdentification

/-! A complete actual carrier boundary produces a unique TRUE rooted cut,
with all edges incident to that SAME root. No T/orbitMem fields are used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CarrierRootedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.CarrierCut WP.V5.Local.ActualSlot
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance rootLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance rootLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

def boundaryDescriptor (Q:IntrinsicPiece B) (QB:IntrinsicBoundaryData B Q) :
    MulticurveCutData n (boundaryCatalogue B Q).card :=
  cutData B hc l (nativeEdges B hc l (boundaryCatalogue B Q))
    (nativeEdges_injective B hc l _) (nativeEdges_simple B hc l _ (boundaryCatalogue_simple B Q))
    (nativeEdges_disjoint B hc l _ (fun a ha b hb hab=>boundaryCatalogue_disjoint B Q QB a b ha hb hab)) beta

def boundaryPiece (Q:IntrinsicPiece B) (QB:IntrinsicBoundaryData B Q)
    (c:Fin (boundaryDescriptor B hc l beta Q QB).components) : IntrinsicPiece B :=
  pieceAt B hc l (nativeEdges B hc l (boundaryCatalogue B Q))
    (nativeEdges_injective B hc l _) (nativeEdges_simple B hc l _ (boundaryCatalogue_simple B Q))
    (nativeEdges_disjoint B hc l _ (fun a ha b hb hab=>boundaryCatalogue_disjoint B Q QB a b ha hb hab)) beta c

/-- The entire actual cut trace is exactly the original physical frontier. -/
theorem physical_frontier (Q:IntrinsicPiece B) (QD:IntrinsicRegionData B Q) :
    frontier (Q.point '' intrinsicInterior Q.model)=
      ⋃i,B.curves.trace (sourceCurve B hc l (nativeEdges B hc l (boundaryCatalogue B Q)) i) := by
  rw [QD.frontier_image]
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj⟩:=mem_iUnion.mp hp
    obtain ⟨i,hi,_huniq⟩:=boundary_edge_labels B hc l Q j
    exact mem_iUnion.mpr ⟨i,hi.symm ▸ hj⟩
  · intro hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    obtain ⟨j,hj⟩:=edge_boundary_label B hc l Q i
    exact mem_iUnion.mpr ⟨j,hj ▸ hi⟩

/-- The SAME physical image chooses exactly one genuine cut component. -/
theorem exists_unique_boundary_root (Q:IntrinsicPiece B) (QD:IntrinsicRegionData B Q)
    (QB:IntrinsicBoundaryData B Q) (hne:(Q.point '' intrinsicInterior Q.model).Nonempty) :
    ∃!c:Fin (boundaryDescriptor B hc l beta Q QB).components,
      Q.point '' intrinsicInterior Q.model=
        (boundaryPiece B hc l beta Q QB c).point '' intrinsicInterior (boundaryPiece B hc l beta Q QB c).model := by
  have hfront:=physical_frontier B hc l Q QD
  have hsub:Q.point '' intrinsicInterior Q.model⊆sourceComplement B hc l
      (nativeEdges B hc l (boundaryCatalogue B Q)):=by
    intro p hp i hi
    have hf:p∈frontier (Q.point '' intrinsicInterior Q.model):=hfront.symm ▸ mem_iUnion.mpr ⟨i,hi⟩
    exact hf.2 (Q.image_open.interior_eq.symm ▸ hp)
  exact exists_unique_piece_of_frontier B hc l (nativeEdges B hc l (boundaryCatalogue B Q))
    (nativeEdges_injective B hc l _) (nativeEdges_simple B hc l _ (boundaryCatalogue_simple B Q))
    (nativeEdges_disjoint B hc l _ (fun a ha b hb hab=>boundaryCatalogue_disjoint B Q QB a b ha hb hab))
    beta _ Q.image_open Q.image_connected hne hsub hfront.subset

/-- All-edge-star is a proved actual frontier incidence fact, without a
component topology assumption, large-genus bound or abstract source field. -/
theorem boundary_root_star (Q:IntrinsicPiece B) (QD:IntrinsicRegionData B Q)
    (QB:IntrinsicBoundaryData B Q) (c:Fin (boundaryDescriptor B hc l beta Q QB).components)
    (hY:Q.point '' intrinsicInterior Q.model=
      (boundaryPiece B hc l beta Q QB c).point '' intrinsicInterior (boundaryPiece B hc l beta Q QB c).model) :
    ∀e:Fin (boundaryCatalogue B Q).card,∃b:Fin 2,(boundaryDescriptor B hc l beta Q QB).edgeVertex (e,b)=c := by
  let F:=boundaryCatalogue B Q
  let kappa:=nativeEdges B hc l F
  let hi:=nativeEdges_injective B hc l F
  let hs:=nativeEdges_simple B hc l F (boundaryCatalogue_simple B Q)
  let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>boundaryCatalogue_disjoint B Q QB a b ha hb hab)
  have hdis:∀e f:Fin F.card,e≠f→Disjoint
      (B.curves.trace (sourceCurve B hc l kappa e)) (B.curves.trace (sourceCurve B hc l kappa f)):=by
    intro e f hef
    apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l _ _).mp
    simpa only [sourceCurve,Equiv.apply_symm_apply] using hd e f hef
  have hsur:=boundary_edge_surjective Q (boundaryPiece B hc l beta Q QB c) QD
    (pieceAt_region B hc l kappa hi hs hd beta c) hY
    (fun e=>sourceCurve B hc l kappa e) hdis (edge_boundary_label B hc l Q)
    (fun j=>(halfSideEquiv B hc l kappa hi hs hd beta c j).val.1)
    (boundary_eq B hc l kappa hi hs hd beta c)
  intro e
  obtain ⟨j,hj⟩:=hsur e
  exact ⟨(halfSideEquiv B hc l kappa hi hs hd beta c j).val.2,
    hj ▸ (halfSideEquiv B hc l kappa hi hs hd beta c j).property⟩

/-- Area is matched as the original full physical measure; Euler matching
follows from Gauss--Bonnet, never from the boundary perimeter. -/
theorem boundary_root_area_euler (Q:IntrinsicPiece B) (QD:IntrinsicRegionData B Q)
    (QB:IntrinsicBoundaryData B Q) (c:Fin (boundaryDescriptor B hc l beta Q QB).components)
    (hY:Q.point '' intrinsicInterior Q.model=
      (boundaryPiece B hc l beta Q QB c).point '' intrinsicInterior (boundaryPiece B hc l beta Q QB c).model) :
    (boundaryPiece B hc l beta Q QB c).model.surface.area univ=Q.model.surface.area univ ∧
      (boundaryPiece B hc l beta Q QB c).model.negativeEuler=Q.model.negativeEuler := by
  have harea:=(pieceAt_region B hc l (nativeEdges B hc l (boundaryCatalogue B Q))
    (nativeEdges_injective B hc l _) (nativeEdges_simple B hc l _ (boundaryCatalogue_simple B Q))
    (nativeEdges_disjoint B hc l _ (fun a ha b hb hab=>boundaryCatalogue_disjoint B Q QB a b ha hb hab)) beta c).area_image
  have he:(boundaryPiece B hc l beta Q QB c).model.surface.area univ=Q.model.surface.area univ:=
    harea.symm.trans ((congrArg B.surface.area hY.symm).trans QD.area_image)
  exact ⟨he,WP.Critical.ShortConfiguration.negativeEuler_eq_of_area_eq _ _ he⟩
end WP.V5.CarrierRootedCut
