import Papers.WP.Proof.Geometry.ActualRelativeExterior.Actual
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ComponentSeparation

/-! OWN exact source application preserving the SAME actual component and
its already proved unique attachment index. No model/collar/index field
is added to any ambient source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CollarInjectivity
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.SupportRelativeCandidate WP.External.ShortComplementaryRegionGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local instance modelLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance modelLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "U" => RNRegion.genericRegion B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D

/-- Every SAME original actual outside component has one of the EXACT
adopted relative models at its already proved ORIGINAL attachment index.
All normal pi1/core/physical-circle prerequisites are supplied by genuine
own producers, including the actual graph-monodromy pi1 SURJECTION. -/
theorem actual_component_relative_models
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (c : ConnectedComponents {p : Space K C // p ∉ (U hD)}) :
    RelativeDisk (RelativeIncidence.outsideComponent (U hD) c)
        (indexedCircle (E hD) (RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD c)) ∨
      (∃ j, RelativeBoundaryAnnulus (RelativeIncidence.outsideComponent (U hD) c)
        (indexedCircle (E hD) (RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD c))
        (indexedCircle (PhysicalBoundary.actualPhysicalCircleSystem B hc l s z hz N hN hNon) j)) ∨
      RelativeCusp (RelativeIncidence.outsideComponent (U hD) c)
        (indexedCircle (E hD) (RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD c)) := by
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
  let p := RelativeIncidence.outsideRepresentative (U hD) c
  obtain ⟨i, hi⟩ := hResult p.val p.property
  have hAttachment : closure (RelativeIncidence.outsideComponent (U hD) c) \ RelativeIncidence.outsideComponent (U hD) c = indexedCircle (E hD) i :=
    RelativeIncidence.relative_cases_attachment hi
  have hIndex : RelativeIncidence.actualOutsideIndex B hc l s z hz N hN hNon D hD c = i :=
    RelativeIncidence.componentAttachmentIndex_unique (U hD) (E hD)
      (RelativeIncidence.actual_attachment_exists B hc l s z hz N hN hNon D hD) c i hAttachment
  rw [hIndex]
  exact hi

end WP.V5.Stage1.CollarInjectivity
