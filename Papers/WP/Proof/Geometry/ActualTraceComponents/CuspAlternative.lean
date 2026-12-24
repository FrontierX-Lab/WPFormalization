import Papers.WP.Proof.Geometry.ActualTraceComponents.CuspGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.TraceComponents
open StrongTrace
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
local instance alternativeLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance alternativeLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D
/-- The cusp branch is now the EXACT existing FullFilling alternative
on the WHOLE actual graph-complement component. The open-cylinder map and
the proper closed cusp end are genuinely constructed on the SAME Q. -/
theorem relativeCusp_whole_component_isCuspFillingCylinder
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N)
    (h : RelativeCusp (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a)))
    {p : (Q).model.surface.Point} (hp : p ∈ tracePiece B hc l s z hz N hN hNon D hD hC a) :
    WP.External.ShortFullFillingGeometry.IsCuspFillingCylinder (Q).model (connectedComponentIn Jᶜ p) := by
  constructor
  · obtain ⟨e⟩ := cusp_tracePiece_homeomorph B hc l s z hz N hN hNon D hD hC a h
    exact ⟨e.trans (Homeomorph.setCongr
      (connectedComponentIn_eq_tracePiece B hc l s z hz N hN hNon D hD hC a hp).symm)⟩
  · have hA : indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a) ⊆
        RNRegion.genericRegion B hc l s z hz N hN hNon D hD :=
      (RelativeIncidence.indexedCircle_subset_frontier (E hD) _).trans
        (frontier_subset_closure.trans_eq
          (RNRegion.genericRegion_compact B hc l s z hz N hN hNon D hD).isClosed.closure_eq)
    obtain ⟨f,CE,_hf,hRange⟩ := relativeCusp_proper_data
      (RNRegion.genericRegion B hc l s z hz N hN hNon D hD) (V hD a)
      (indexedCircle (E hD) (Fintype.equivFin (D.rotation.BoundaryCycle N) a))
      (RNRegion.genericRegion_regular_closed B hc l s z hz N hN hNon D hD)
      (ExteriorConsequences.actualCycleComponent_isOpen B hc l s z hz N hN hNon D hD a)
      (CollarInjectivity.outsideComponent_subset_compl _ _) hA h
    refine ⟨WP.Critical.PantsCluster.mapClosedLoop ⟨(H).symm,(H).symm.continuous⟩ f,
      transportCuspEnd (H).symm f CE,?_⟩
    rw [transportCuspEnd_range,(H).image_symm]
    exact properCusp_range_in_whole_component B hc l s z hz N hN hNon D hD hC a f CE hRange hp

end WP.V5.Stage1.TraceComponents
