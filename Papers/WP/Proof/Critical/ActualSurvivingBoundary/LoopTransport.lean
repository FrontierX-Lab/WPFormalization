import Papers.WP.Proof.Geometry.ActualPhysicalBoundary.PrimitiveProjection
import Papers.WP.Proof.Geometry.ActualRNRegion.GenericRegion
import Papers.WP.Proof.External.CompactSubsurfaceComplement

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SurvivingBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.SubsurfaceCandidate

/-- Unoriented free homotopy is functorial for an actual continuous map,
including the reversed second loop. -/
theorem unoriented_postcompose {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {f g : ClosedLoop X} (h : f.UnorientedFreelyHomotopic g) (p : C(X, Y)) :
    (ClosedLoop.postcompose f p).UnorientedFreelyHomotopic (ClosedLoop.postcompose g p) := by
  rcases h with h | h
  · exact Or.inl (ClosedLoop.homotopy_postcompose h p)
  · exact Or.inr (ClosedLoop.homotopy_postcompose h p)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
variable (D : NeighborhoodData N)

/-- The original ambient map on the actual generic quotient. -/
def genericAmbientMap : C(Space K C, B.surface.Point) :=
  (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon).comp
    (⟨(H).symm, (H).symm.continuous⟩ : C(Space K C, (Q).model.surface.Point))

/-- The generic physical boundary-circle parameter maps EXACTLY to the
original native primitive one-period loop before its ambient projection. -/
theorem physical_circle_postcompose (j : Fin (Q).model.boundaries) :
    ClosedLoop.postcompose
      (boundaryCircleLoop (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j)
      (genericAmbientMap B hc l s z hz N hN hNon) =
        ClosedLoop.postcompose (primitiveLoop (Q).model ((Q).boundary.curve j))
          (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) := by
  apply ClosedLoop.ext_map
  ext t
  have he : (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon
      (j, Quot.mk loopCircleEndpoint t)).val =
        (H) ((primitiveLoop (Q).model ((Q).boundary.curve j)).map t) :=
    Subtype.ext (PhysicalBoundary.actualPhysicalCircleSystem_period B hc l s z hz N hN hNon j t)
  change (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)
    ((H).symm (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon
      (j, Quot.mk loopCircleEndpoint t)).val) = _
  rw [he, (H).symm_apply_apply]
  rfl

/-- The generic RN-circle index is the SAME original literal boundary
cycle, with its exact once parametrization and original ambient loop. -/
theorem rn_circle_postcompose
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (i : Fin (Fintype.card (D.rotation.BoundaryCycle N))) :
    ClosedLoop.postcompose
      (boundaryCircleLoop (RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D hD) i)
      (genericAmbientMap B hc l s z hz N hN hNon) =
        frontierCycle B N D CY ((Fintype.equivFin (D.rotation.BoundaryCycle N)).symm i) := by
  rw [← RNBoundary.cycleInCore_ambient B hc l s z hz N hN hNon D hD]
  apply ClosedLoop.ext_map
  ext t
  have he : (RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D hD
      (i, Quot.mk loopCircleEndpoint t)).val =
        (H) ((RNBoundary.cycleInCore B hc l s z hz N hN hNon D hD
          ((Fintype.equivFin (D.rotation.BoundaryCycle N)).symm i)).map t) := rfl
  change (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon)
    ((H).symm (RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D hD
      (i, Quot.mk loopCircleEndpoint t)).val) = _
  rw [he, (H).symm_apply_apply]
  rfl

end WP.V5.Stage1.SurvivingBoundary
