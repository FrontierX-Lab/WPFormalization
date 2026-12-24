import Papers.WP.Proof.Geometry.ActualRNRegion.CoreEmbedding
import Papers.WP.Proof.Geometry.ActualConvexDomainOrbitSubspace

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNRegion
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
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
local instance interiorLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance interiorLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The actual full native orbit map identifies the original completion's
intrinsic interior with the literal projected convex-core interior. -/
theorem actualFullOrbitMap_preimage_interior :
    (CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon) ⁻¹' interior (imageDomain K C) =
      intrinsicInterior (Q).model := by
  have hdom : (Q).model.surface.domain = C := by
    rw [CorePI1.actualCorePiece_as_sourceCut]
    rfl
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := (Q).model.surface.surjective_on_domain p
    rw [Set.mem_preimage, CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon x hx] at hp
    have hi : x ∈ interior C := by
      have hp' : x ∈ OrbitSurface.projection K ⁻¹' interior (imageDomain K C) := hp
      rwa [preimage_interior K C (FiniteCut.pieceDomain_invariant l.group F z)] at hp'
    exact ⟨x, by simpa only [hdom] using hi, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon x (interior_subset hx)]
    change x ∈ OrbitSurface.projection K ⁻¹' interior (imageDomain K C)
    rw [preimage_interior K C (FiniteCut.pieceDomain_invariant l.group F z)]
    simpa only [hdom] using hx

/-- Openness is proved for the SAME completed native surface; it is not
an added manifold/interior compatibility field. -/
theorem actual_intrinsicInterior_isOpen : IsOpen (intrinsicInterior (Q).model) := by
  rw [← actualFullOrbitMap_preimage_interior B hc l s z hz N hN hNon]
  exact isOpen_interior.preimage (CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon).continuous

end WP.V5.Stage1.RNRegion
