import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.RNLoops

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
local notation "H" => SourceLoops.sourceLoopStraightening B hc l
variable (D : NeighborhoodData N)
local instance nativeCycleLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance nativeCycleLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The literal RN frontier loop mapped into the SAME actual completed core.
No geodesic representative, peripheral exclusion, or boundary choice enters
this definition; it applies to every original RN boundary cycle. -/
def cycleInCore (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : D.rotation.BoundaryCycle N) : ClosedLoop (Q).model.surface.Point :=
  ClosedLoop.postcompose {
    map := ⟨fun t => (D.boundaryHomeo ((cycleClosedLoop N D.rotation CY c).map t)).val, by fun_prop⟩
    closed := congrArg (fun p => (D.boundaryHomeo p).val) (cycleClosedLoop N D.rotation CY c).closed }
    (NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD)

theorem cycleInCore_ambient (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : D.rotation.BoundaryCycle N) :
    ClosedLoop.postcompose (cycleInCore B hc l s z hz N hN hNon D hD c)
      (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon) =
        frontierCycle B N D CY c := by
  apply ClosedLoop.ext_map
  ext t
  exact NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD
    (D.boundaryHomeo ((cycleClosedLoop N D.rotation CY c).map t)).val

/-- Preserve the actual NATIVE once free-homotopy class of every positive
RN cycle, rather than remembering only its possibly duplicated ambient
primitive image. The native representative lies in the SAME literal core
and the homotopy is in its full native orbit. -/
theorem essential_cycle_native_class_full
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : EssentialCycle B N D CY) :
    let δ := straightenedLoop B hc H (essentialFrontier B N D CY)
      (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) c
    ∃ b : Classes.Primitive K,
      (Q).primitiveProjection (ULift.up b) = δ ∧
      ∃ v : PrimitiveAxis (DeckGroup K) C,
        Classes.classOf K (forgetAxis K C v) = b ∧
        (ClosedLoop.postcompose (cycleInCore B hc l s z hz N hN hNon D hD c.val)
          (CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon)).FreelyHomotopic
            (FreeLoops.primitiveLoop K (forgetAxis K C v)) := by
  let f := cycleInCore B hc l s z hz N hN hNon D hD c.val
  let fK := ClosedLoop.postcompose f (CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon)
  have he : SourceLoops.mapLoop (CoherentLift.sourceIsometry B.surface hc l)
      (ClosedLoop.postcompose fK (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z))) =
        frontierCycle B N D CY c.val := by
    rw [← cycleInCore_ambient B hc l s z hz N hN hNon D hD c.val]
    apply ClosedLoop.ext_map
    ext t
    exact (CorePI1.actualPiecePoint_factorization B hc l s z hz N hN hNon (f.map t)).symm
  apply CoreLoopPrimitive.exists_sourceCut_class_of_loop B hc l F z
    (CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon)
    (CorePI1.actualBoundaryCut_simple B hc l s z hz N hN hNon)
    (CorePI1.actualBoundaryCut_disjoint B hc l s z hz N hN hNon) fK
  rw [he]
  exact ClosedLoop.unoriented_symm (straightenedLoop_class B hc H (essentialFrontier B N D CY)
    (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) c)

end WP.V5.Stage1.RNBoundary
