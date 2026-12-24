import Papers.WP.Proof.Geometry.ActualNativeFaces.Index
import Papers.WP.Proof.Geometry.ActualTraceFillingModels.WholeAlternatives

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaces
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint
open StrongTrace TraceComponents

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃γ ∈ s,¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "J" => nativeGraph B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)


/-- Every ACTUAL quotient-connected face has one of the already constructed
whole-component models on this OWN support. Physical boundary slots and the
proper cusp-end data are retained; no ambient nonwaist conclusion follows. -/
theorem face_full_alternatives
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (c : (graphFaces B hc l s z hz N hN hNon)) :
    Nonempty (((graphFaceRegion B hc l s z hz N hN hNon) c) ≃ₜ ℂ) ∨
      WP.External.ShortFullFillingGeometry.IsBoundaryFillingCylinder (Q).model (Q).boundary ((graphFaceRegion B hc l s z hz N hN hNon) c) ∨
      WP.External.ShortFullFillingGeometry.IsCuspFillingCylinder (Q).model ((graphFaceRegion B hc l s z hz N hN hNon) c) := by
  obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
  have he : graphFaceRegion B hc l s z hz N hN hNon (ConnectedComponents.mk p)=
      connectedComponentIn Jᶜ p.val := component_fibre_mk Jᶜ p.val p.property
  rw [he]
  exact TraceModels.graph_component_full_alternatives B hc l s z hz N hN hNon D hD hC p.val p.property

/-- The ACTUAL component attached to an original cycle retains precisely
that cycle's existing physical/cusp/disk model, through the genuine index
bijection rather than a freely supplied component classifier. -/
theorem cycle_face_full_alternatives
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (hC : SpineCollars D) (a : D.rotation.BoundaryCycle N) :
    Nonempty (((graphFaceRegion B hc l s z hz N hN hNon) (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC a)) ≃ₜ ℂ) ∨
      WP.External.ShortFullFillingGeometry.IsBoundaryFillingCylinder (Q).model (Q).boundary
        ((graphFaceRegion B hc l s z hz N hN hNon) (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC a)) ∨
      WP.External.ShortFullFillingGeometry.IsCuspFillingCylinder (Q).model
        ((graphFaceRegion B hc l s z hz N hN hNon) (cycleFaceEquiv B hc l s z hz N hN hNon D hD hC a)) :=
  face_full_alternatives B hc l s z hz N hN hNon D hD hC _

end WP.V5.Stage1.NativeFaces
