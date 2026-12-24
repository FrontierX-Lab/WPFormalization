import Papers.WP.Proof.Geometry.ActualPhysicalBoundary.CircleSystem
import Papers.WP.Proof.Geometry.ActualRNRegion.OrbitSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.PhysicalBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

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
local instance physicalLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance physicalLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The native original completion's physical boundary is EXACTLY the
physical projected frontier in the generic convex quotient. -/
theorem actualCoreSpaceHomeomorph_preimage_boundary :
    (H) ⁻¹' boundary K C = intrinsicBoundary (Q).model := by
  have hdom : (Q).model.surface.domain = C := by
    rw [CorePI1.actualCorePiece_as_sourceCut]
    rfl
  ext p
  constructor
  · intro hp
    change CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon p ∈ frontier (imageDomain K C) at hp
    obtain ⟨x, hx, rfl⟩ := (Q).model.surface.surjective_on_domain p
    rw [CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon x hx] at hp
    have hf : x ∈ frontier C := by
      have hp' : x ∈ OrbitSurface.projection K ⁻¹' frontier (imageDomain K C) := hp
      rwa [preimage_frontier K C (FiniteCut.pieceDomain_invariant l.group F z)] at hp'
    exact ⟨x, by simpa only [hdom] using hf, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxd : x ∈ (Q).model.surface.domain :=
      (frontier_subset_closure.trans_eq (Q).model.surface.domain_closed.closure_eq) hx
    change CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon ((Q).model.surface.project x) ∈
      frontier (imageDomain K C)
    rw [CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon x hxd]
    change x ∈ OrbitSurface.projection K ⁻¹' frontier (imageDomain K C)
    rw [preimage_frontier K C (FiniteCut.pieceDomain_invariant l.group F z)]
    simpa only [hdom] using hx

/-- All original native physical boundary indices, with complete actual
circle images in the SAME generic quotient. This is not an ambient
geodesic deduplication. -/
def actualPhysicalCircleSystem :
    (Fin (Q).model.boundaries × LoopCircle) ≃ₜ boundary K C :=
  (boundaryCircleSystem (Q).model (Q).boundary).trans
    ((H).subtype (fun p => by
      change p ∈ intrinsicBoundary (Q).model ↔ p ∈ (H) ⁻¹' boundary K C
      rw [actualCoreSpaceHomeomorph_preimage_boundary B hc l s z hz N hN hNon]))

/-- Exact once primitive-period parametrization in the original native
boundary label, preserved through the actual generic-space map. -/
theorem actualPhysicalCircleSystem_period (j : Fin (Q).model.boundaries) (t : unitInterval) :
    (actualPhysicalCircleSystem B hc l s z hz N hN hNon (j, Quot.mk loopCircleEndpoint t)).val.val =
      CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon ((primitiveLoop (Q).model ((Q).boundary.curve j)).map t) := rfl

end WP.V5.Stage1.PhysicalBoundary
