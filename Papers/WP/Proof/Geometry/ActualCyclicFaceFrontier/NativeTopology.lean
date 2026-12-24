import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.ComponentBoundary
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.NativeRegion
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.CyclicFrontier
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open StrongTrace NativeFaces NativeFaceMetric CyclicMetric

/-- Genuine Klein convexity gives local path connectedness of the actual
possibly NONCOMPACT hyperbolic convex domain. No compactness is inferred. -/
theorem convex_domain_locallyPathConnected (C : Set ℍ) (hC : GeodesicallyConvex C) :
    LocallyPathConnectedSpace C := by
  have hi : IsEmbedding klein := by
    change IsEmbedding ((Subtype.val : Metric.ball (0:ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
  let : LocallyPathConnectedSpace (klein '' C) := (convex_klein_image C hC).locallyPathConnectedSpace
  exact (hi.homeomorphImage C).symm.locallyPathConnectedSpace

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The SAME partial native core is locally path connected by its actual
convex-domain quotient and exact ULift homeomorphism. -/
theorem actual_native_locallyPathConnected : LocallyPathConnectedSpace (Q).model.surface.Point := by
  let : LocallyPathConnectedSpace D := convex_domain_locallyPathConnected D
    (FiniteCut.pieceDomain_geodesicallyConvex l.group F z)
  let : LocallyPathConnectedSpace (Space K D) :=
    (restrictedProjection_openQuotient K D (FiniteCut.pieceDomain_invariant l.group F z)).isQuotientMap.locallyPathConnectedSpace
  exact (RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon).symm.isQuotientMap.locallyPathConnectedSpace

/-- Ordinary local connectedness is derived from the same actual local
path connectedness, not separately postulated. -/
theorem actual_native_locallyConnected : LocallyConnectedSpace (Q).model.surface.Point := by
  let : LocallyPathConnectedSpace (Q).model.surface.Point := actual_native_locallyPathConnected B hc l s z hz N hN hNon
  infer_instance

/-- Every original native graph-complement component is relatively OPEN
in the actual core, including the physical-boundary branch. -/
theorem actual_native_face_region_open (c : graphFaces B hc l s z hz N hN hNon) :
    IsOpen (graphFaceRegion B hc l s z hz N hN hNon c) := by
  let : LocallyConnectedSpace (Q).model.surface.Point := actual_native_locallyConnected B hc l s z hz N hN hNon
  let O : Set (Q).model.surface.Point := (nativeGraph B hc l s z hz N hN hNon)ᶜ
  have hO : IsOpen O := (nativeGraph_compact B hc l s z hz N hN hNon).isClosed.isOpen_compl
  let : LocallyConnectedSpace O := hO.locallyConnectedSpace
  let : DiscreteTopology (graphFaces B hc l s z hz N hN hNon) :=
    inferInstanceAs (DiscreteTopology (ConnectedComponents O))
  exact hO.isOpenMap_subtype_val _ ((isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe)

/-- The RELATIVE native frontier contains only the native graph. Physical
cuffs belong instead to the full-orbit frontier of the whole core. -/
theorem actual_native_face_frontier_subset_graph (c : graphFaces B hc l s z hz N hN hNon) :
    frontier (graphFaceRegion B hc l s z hz N hN hNon c) ⊆ nativeGraph B hc l s z hz N hN hNon := by
  let C := graphFaceRegion B hc l s z hz N hN hNon c
  let G := nativeGraph B hc l s z hz N hN hNon
  have hclosed : IsClosed ((Subtype.val : {p : (Q).model.surface.Point // p ∉ G} → _) ⁻¹' C) := by
    change IsClosed ((Subtype.val : {p : (Q).model.surface.Point // p ∉ G} → _) ⁻¹'
      (Subtype.val '' ((ConnectedComponents.mk : {p : (Q).model.surface.Point // p ∉ G} → _) ⁻¹' {c})))
    rw [preimage_image_eq _ Subtype.val_injective]
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    have he : ((ConnectedComponents.mk : {p : (Q).model.surface.Point // p ∉ G} → _) ⁻¹' {ConnectedComponents.mk p}) =
        connectedComponent p := by ext q;exact ConnectedComponents.coe_eq_coe'
    rw [he]
    exact isClosed_connectedComponent
  have hsub : C ⊆ Gᶜ := by rintro p ⟨q,_hq,rfl⟩;exact q.property
  have hcl := closure_subset_union_of_closed_complement G C hsub hclosed
  intro p hp
  rcases hcl hp.1 with hpC | hpG
  · exact False.elim (hp.2 ((actual_native_face_region_open B hc l s z hz N hN hNon c).interior_eq.symm ▸ hpC))
  · exact hpG

end WP.V5.Stage1.CyclicFrontier
