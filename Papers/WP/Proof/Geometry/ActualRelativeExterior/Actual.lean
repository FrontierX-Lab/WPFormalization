import Papers.WP.Proof.Geometry.ActualRelativeExterior.Completeness
import Papers.WP.Proof.Geometry.ActualRelativeExterior.LocalConnected
import Papers.WP.Proof.Geometry.ActualRNRegion.GenericRegion
import Papers.WP.Proof.Geometry.ActualPhysicalBoundary.NormalGeometry
import Papers.WP.Proof.External.RelativeCompactSubsurfaceComplement

/-! OWN actual exterior incidence on the SAME original support/network.
Actual inclusion-on-pi1 SURJECTIVITY is invoked from its genuine monodromy
supplier; neither Euler equality nor a chosen curve-generator group replaces
it. The only relative source is the EXACT adopted strengthened ordinary one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RelativeIncidence
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.SupportRelativeCandidate

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "U" => RNRegion.genericRegion B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D

/-- On the literal actual RN exterior, EVERY original outside component's
actual closure-minus-component is exactly ONE whole indexed frontier circle.
All normal finite-type/area/physical-frontier/pi1 hypotheses are genuinely
supplied on the SAME core; no attachment or incidence source field is added. -/
theorem actual_attachment_exists
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    ∀ p ∈ (U hD)ᶜ, ∃ i, closure (connectedComponentIn (U hD)ᶜ p) \
      connectedComponentIn (U hD)ᶜ p = indexedCircle (E hD) i := by
  let : PathConnectedSpace (U hD) := isPathConnected_iff_pathConnectedSpace.mp
    (RNRegion.genericRegion_isPathConnected B hc l s z hz N hN hNon D hD
      ⟨B.surface.project z, hN.symm ▸ hz⟩)
  let x : (U hD) := Classical.choice (inferInstance : Nonempty (U hD))
  have hResult := SupportRelativeClassical.compact_subsurface_relative_exterior.2 K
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
    (U hD) (RNRegion.genericRegion_compact B hc l s z hz N hN hNon D hD)
    (RNRegion.genericRegion_regular_closed B hc l s z hz N hN hNon D hD)
    (RNRegion.genericRegion_subset_interior B hc l s z hz N hN hNon D hD)
    (Fintype.card (D.rotation.BoundaryCycle N)) (E hD) x
    (RNRegion.genericRegion_inclusion_pi1_surjective B hc l s z hz N hN hNon D hD x)
  intro p hp
  obtain ⟨i, hi⟩ := hResult p hp
  exact ⟨i, relative_cases_attachment hi⟩

/-- The actual original component-to-frontier-index map, with literal
original dart-cycle labels and no relabelling by ambient geodesic class. -/
def actualOutsideIndex
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    ConnectedComponents {p : Space K C // p ∉ (U hD)} →
      Fin (Fintype.card (D.rotation.BoundaryCycle N)) :=
  componentAttachmentIndex (U hD) (E hD) (actual_attachment_exists B hc l s z hz N hN hNon D hD)

/-- Exact WHOLE attachment law for every original actual outside component. -/
theorem actualOutsideIndex_spec
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (c : ConnectedComponents {p : Space K C // p ∉ (U hD)}) :
    closure (outsideComponent (U hD) c) \ outsideComponent (U hD) c =
      indexedCircle (E hD) (actualOutsideIndex B hc l s z hz N hN hNon D hD c) :=
  componentAttachmentIndex_spec (U hD) (E hD) (actual_attachment_exists B hc l s z hz N hN hNon D hD) c

/-- Genuine completeness: EVERY actual original frontier-circle index is
hit by an actual outside component. Different-component injectivity is NOT
claimed; it requires the remaining one-exterior-side argument. -/
theorem actualOutsideIndex_surjective
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    Function.Surjective (actualOutsideIndex B hc l s z hz N hN hNon D hD) := by
  let : LocallyConnectedSpace (Space K C) := convexQuotient_locallyConnected K C
    (FiniteCut.pieceDomain_invariant l.group F z) (FiniteCut.pieceDomain_geodesicallyConvex l.group F z)
  exact componentAttachmentIndex_surjective (U hD)
    (RNRegion.genericRegion_compact B hc l s z hz N hN hNon D hD).isClosed (E hD)
    (actual_attachment_exists B hc l s z hz N hN hNon D hD)

end WP.V5.Stage1.RelativeIncidence
