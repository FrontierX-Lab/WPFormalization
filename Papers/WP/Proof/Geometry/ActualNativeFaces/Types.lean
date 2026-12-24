import Papers.WP.Proof.Geometry.ActualTraceComponents.Whole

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
/-- Literal connected-component type of the SAME graph in its OWN core. -/
abbrev graphFaces := ConnectedComponents
  {p : (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.Point //
    p ∉ StrongTrace.nativeGraph B hc l s z hz N hN hNon}

/-- The literal original quotient-component fibre as a subset of the
same native core. This is a concrete specialization, not a face decoder. -/
abbrev graphFaceRegion (c : graphFaces B hc l s z hz N hN hNon) :
    Set (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.Point :=
  Subtype.val '' ((ConnectedComponents.mk :
    {p : (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.Point //
      p ∉ StrongTrace.nativeGraph B hc l s z hz N hN hNon} →
    graphFaces B hc l s z hz N hN hNon) ⁻¹' Set.singleton c)

end WP.V5.Stage1.NativeFaces
