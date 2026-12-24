import Papers.WP.Proof.Critical.ActualSurvivingBoundary.LoopTransport
import Papers.WP.Proof.External.ShortSupportingConstructionGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SurvivingBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortSupportingConstructionGeometry
open WP.Critical.ShortConfiguration WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
local instance surviveLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance surviveLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)

/-- EVERY physical boundary side of the SAME original actual core retains
a DISTINCT original RN boundary cycle and its original once free class.
All normal generic-subsurface prerequisites and source/circle identifications
are genuine own producers. The only new ordinary root has independently
approved generic physical-boundary scope, with no RN or budget output. -/
def actualSupportingBoundaryRealization
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    SupportingBoundaryRealization (Q) N D CY := by
  let U := RNRegion.genericRegion B hc l s z hz N hN hNon D hD
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (RNRegion.genericRegion_isPathConnected B hc l s z hz N hN hNon D hD
      ⟨B.surface.project z, hN.symm ▸ hz⟩)
  let x : U := Classical.choice (inferInstance : Nonempty U)
  have hResult := SubsurfaceClassical.generic_compact_subsurface_complement K
    (PhysicalBoundary.actual_cutGroup_FG B hc l s z hz N hN hNon)
    (PhysicalBoundary.actual_cutGroup_not_isCyclic B hc l s z hz N hN hNon) C
    (FiniteCut.pieceDomain_invariant l.group F z) (FiniteCut.pieceDomain_closed l.group F z)
    (FiniteCut.pieceDomain_geodesicallyConvex l.group F z)
    (FiniteCut.pieceDomain_interior_nonempty l.group F z (CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon))
    (FiniteCut.pieceDomain_locallyGeodesicBoundary l.group F
      (CorePI1.actualBoundaryCut_simple B hc l s z hz N hN hNon)
      (CorePI1.actualBoundaryCut_disjoint B hc l s z hz N hN hNon) z
      (CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon))
    (PhysicalBoundary.actual_cutCore_finite_area B hc l s z hz N hN hNon)
    (PhysicalBoundary.actual_cutCore_compact_frontier B hc l s z hz N hN hNon)
    (Q).model.boundaries (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon)
    U (RNRegion.genericRegion_compact B hc l s z hz N hN hNon D hD)
    (RNRegion.genericRegion_regular_closed B hc l s z hz N hN hNon D hD)
    (RNRegion.genericRegion_subset_interior B hc l s z hz N hN hNon D hD)
    (Fintype.card (D.rotation.BoundaryCycle N))
    (RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D hD) x
    (RNRegion.genericRegion_inclusion_pi1_surjective B hc l s z hz N hN hNon D hD x)
  let i := hResult.2.choose
  have hi := hResult.2.choose_spec
  refine { cycle := i.trans (Fintype.equivFin (D.rotation.BoundaryCycle N)).symm.toEmbedding
           homotopic := ?_ }
  intro j
  have hh := unoriented_postcompose (hi j) (genericAmbientMap B hc l s z hz N hN hNon)
  rw [physical_circle_postcompose B hc l s z hz N hN hNon,
    rn_circle_postcompose B hc l s z hz N hN hNon D hD] at hh
  exact ClosedLoop.unoriented_trans
    (PhysicalBoundary.actual_primitive_projection_homotopy B hc l s z hz N hN hNon ((Q).boundary.curve j)) hh

end WP.V5.Stage1.SurvivingBoundary
