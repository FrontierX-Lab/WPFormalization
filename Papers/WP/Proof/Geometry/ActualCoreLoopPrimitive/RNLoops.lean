import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.ActualCore
import Papers.WP.Proof.Geometry.ActualNeighborhoodCoreMap.Point
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary
import Papers.WP.Proof.Topology.FiniteCyclicInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreLoopPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
local notation "H" => SourceLoops.sourceLoopStraightening B hc l

/-- Every positive actual RN frontier cycle tightens to an actual native
primitive of the SAME original core. The true simple/positive loop theorem
supplies the ambient primitive; no merely essential/peripheral surrogate is used.
This does not yet identify that native primitive as a physical boundary slot. -/
theorem essential_RN_cycle_has_native_class
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : EssentialCycle B N D CY) :
    let δ := straightenedLoop B hc H (essentialFrontier B N D CY)
      (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) c
    ∃ b : Classes.Primitive (FiniteCut.pieceGroup l.group
      (CorePI1.actualBoundaryCut B hc l s z hz N hN hNon) z),
      (Q).primitiveProjection (ULift.up b) = δ := by
  let walk := cycleClosedLoop N D.rotation CY c.val
  let a : ClosedLoop D.region := {
    map := ⟨fun t => (D.boundaryHomeo (walk.map t)).val, by fun_prop⟩
    closed := congrArg (fun p => (D.boundaryHomeo p).val) walk.closed }
  let f := ClosedLoop.postcompose a (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD)
  have he : ClosedLoop.postcompose f (coreAmbientMap B hc l s z hz N hN hNon) =
      frontierCycle B N D CY c.val := by
    apply ClosedLoop.ext_map
    ext t
    exact NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD
      (D.boundaryHomeo (walk.map t)).val
  have hh := straightenedLoop_class B hc H (essentialFrontier B N D CY)
    (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) c
  apply exists_actualCore_class_of_loop B hc l s z hz N hN hNon f
  rw [he]
  exact ClosedLoop.unoriented_symm hh

end WP.V5.Stage1.CoreLoopPrimitive
