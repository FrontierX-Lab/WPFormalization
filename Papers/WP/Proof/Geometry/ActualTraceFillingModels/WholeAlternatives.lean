import Papers.WP.Proof.Geometry.ActualTraceFillingModels.BoundaryBranch

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.TraceModels
open StrongTrace TraceComponents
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
local instance wrapperLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance wrapperLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (D : NeighborhoodData N)
local notation "R" => RNRegion.nativeRegion B hc l s z hz N hN hNon D
local notation "J" => nativeGraph B hc l s z hz N hN hNon
local notation "H" => RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon

local notation "V" => ExteriorConsequences.actualCycleComponent B hc l s z hz N hN hNon D
local notation "E" => RNRegion.genericFiniteCircleFrontierHomeomorph B hc l s z hz N hN hNon D
/-- ALL exact FullFilling-shaped alternatives for the WHOLE component of
the SAME actual graph in its OWN support. Every model is now genuinely
constructed; original physical R.curve labels and proper cusp ends remain. -/
theorem graph_component_full_alternatives
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (hC : SpineCollars D) (p : (Q).model.surface.Point) (hp : p ∉ J) :
    Nonempty ((connectedComponentIn Jᶜ p) ≃ₜ ℂ) ∨
      WP.External.ShortFullFillingGeometry.IsBoundaryFillingCylinder (Q).model (Q).boundary (connectedComponentIn Jᶜ p) ∨
      WP.External.ShortFullFillingGeometry.IsCuspFillingCylinder (Q).model (connectedComponentIn Jᶜ p) := by
  obtain ⟨a,heq,_hu⟩ := traceComponent_unique_cycle B hc l s z hz N hN hNon D hD hC p hp
  have hpa : p ∈ tracePiece B hc l s z hz N hN hNon D hD hC a := heq ▸ mem_connectedComponentIn hp
  rcases ExteriorConsequences.actualCycleComponent_models B hc l s z hz N hN hNon D hD a with hd | hb | hcusp
  · exact Or.inl (relativeDisk_whole_component_plane B hc l s z hz N hN hNon D hD hC a hd hpa)
  · obtain ⟨j,hj⟩ := hb
    exact Or.inr (Or.inl (relativeBoundary_whole_component_isBoundaryFillingCylinder B hc l s z hz N hN hNon D hD hC a j hj hpa))
  · exact Or.inr (Or.inr (relativeCusp_whole_component_isCuspFillingCylinder B hc l s z hz N hN hNon D hD hC a hcusp hpa))

/-- One actual strong-neighborhood existence application discharges EVERY
collar/model/connected-component prerequisite. No desired filling, topology
or homeomorphism field is assumed. This concerns only its own actual graph
support, and says nothing about a different ambient nonwaist trace. -/
theorem actual_graph_complement_full_alternatives
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t))
    (p : (Q).model.surface.Point) (hp : p ∉ J) :
    Nonempty ((connectedComponentIn Jᶜ p) ≃ₜ ℂ) ∨
      WP.External.ShortFullFillingGeometry.IsBoundaryFillingCylinder (Q).model (Q).boundary (connectedComponentIn Jᶜ p) ∨
      WP.External.ShortFullFillingGeometry.IsCuspFillingCylinder (Q).model (connectedComponentIn Jᶜ p) := by
  obtain ⟨D0,hD0,hC0⟩ := actual_support_collared_neighborhood B hc l s z hz N hN hNon ha
  exact graph_component_full_alternatives B hc l s z hz N hN hNon D0 hD0 hC0 p hp

end WP.V5.Stage1.TraceModels
