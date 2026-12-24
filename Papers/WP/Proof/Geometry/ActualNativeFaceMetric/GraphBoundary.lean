import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.ActualFaces
import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.SectionFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaceMetric
open Set MeasureTheory _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open NativeFaces StrongTrace

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local notation "G" => nativeGraph B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The original native full-orbit inclusion is genuinely CLOSED, through
the same original closed convex quotient subspace and exact ULift homeomorphism. -/
theorem actual_native_full_orbit_closedEmbedding : IsClosedEmbedding J := by
  let H := RNRegion.actualCoreSpaceHomeomorph B hc l s z hz N hN hNon
  change IsClosedEmbedding ((Subtype.val : Space K C → OrbitSurface K) ∘ H)
  exact (imageDomain_closed K C (FiniteCut.pieceDomain_invariant l.group F z)
    (FiniteCut.pieceDomain_closed l.group F z)).isClosedEmbedding_subtypeVal.comp H.isClosedEmbedding

/-- The whole closure of an actual PLANE face stays in the actual native
interior; its genuine frontier consists only of the original native graph.
No metric collar extension or piecewise-smooth boundary is inferred. -/
theorem actual_plane_face_closure_and_frontier
    (c : graphFaces B hc l s z hz N hN hNon)
    (he : Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c) ≃ₜ ℂ)) :
    closure (graphFaceRegion B hc l s z hz N hN hNon c) ⊆ intrinsicInterior (Q).model ∧
      frontier (graphFaceRegion B hc l s z hz N hN hNon c) ⊆ G := by
  let A := graphFaceRegion B hc l s z hz N hN hNon c
  have hsub : A ⊆ Gᶜ := by rintro p ⟨q,_hq,rfl⟩;exact q.property
  have hclosed : IsClosed ((Subtype.val : {p : (Q).model.surface.Point // p ∉ G} →
      (Q).model.surface.Point) ⁻¹' A) := by
    change IsClosed ((Subtype.val : {p : (Q).model.surface.Point // p ∉ G} →
      (Q).model.surface.Point) ⁻¹' (Subtype.val ''
        ((ConnectedComponents.mk : {p : (Q).model.surface.Point // p ∉ G} →
          graphFaces B hc l s z hz N hN hNon) ⁻¹' {c})))
    rw [preimage_image_eq _ Subtype.val_injective]
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    have hcomp : ((ConnectedComponents.mk : {p : (Q).model.surface.Point // p ∉ G} →
        graphFaces B hc l s z hz N hN hNon) ⁻¹' {ConnectedComponents.mk p}) =
        connectedComponent p := by
      ext q
      exact ConnectedComponents.coe_eq_coe'
    rw [hcomp]
    exact isClosed_connectedComponent
  have hcl := closure_subset_union_of_closed_complement G A hsub hclosed
  obtain ⟨_L,_hLo,_hLi,_hSect,_hLI,hAI,hOpen,_hArea,_hMetric⟩ :=
    actual_plane_face_metric_lift B hc l s z hz N hN hNon c he
  have hGI : G ⊆ intrinsicInterior (Q).model := by
    rintro p ⟨q,rfl⟩
    exact CorePI1.actualCarrierPoint_interior B hc l s z hz N hN hNon q
  constructor
  · exact hcl.trans (union_subset hAI hGI)
  · intro p hp
    rcases hcl hp.1 with hpA | hpG
    · exact False.elim (hp.2 (by rwa [hOpen.interior_eq]))
    · exact hpG

/-- Every FINITE upstairs frontier point of the actual plane-face section
projects to the SAME native graph and remains inside the TRUE core domain.
This is a genuine boundary-set bridge, not an assumed side parametrization. -/
theorem plane_face_section_frontier_native_graph
    (c : graphFaces B hc l s z hz N hN hNon)
    (he : Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c) ≃ₜ ℂ))
    (L : C(graphFaceRegion B hc l s z hz N hN hNon c,ℍ))
    (ho : IsOpenEmbedding L)
    (hp : ∀ p, OrbitSurface.projection K (L p) = J p.val) :
    frontier (range L) ⊆ interior (Q).model.surface.domain ∩
      (Q).model.surface.project ⁻¹' G := by
  let A := graphFaceRegion B hc l s z hz N hN hNon c
  let i : A → OrbitSurface K := fun p => J p.val
  have hi : Function.Injective i :=
    (actual_full_orbit_isometry B hc l s z hz N hN hNon).injective.comp Subtype.val_injective
  have hf := cover_section_frontier_maps_frontier K i hi L ho hp
  have hr : range i = J '' A := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩;exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hpA,rfl⟩;exact ⟨⟨p,hpA⟩,rfl⟩
  have him : OrbitSurface.projection K '' range L = J '' A := by
    rw [←Set.range_comp,←hr]
    exact congrArg Set.range (funext hp)
  have hOpen : IsOpen (J '' A) := him ▸
    (OrbitSurface.isOpenQuotientMap_projection K).isOpenMap _ ho.isOpen_range
  intro w hw
  have hwf := hf hw
  change OrbitSurface.projection K w ∈ frontier (range i) at hwf
  rw [hr] at hwf
  have hwcl := hwf.1
  rw [(actual_native_full_orbit_closedEmbedding B hc l s z hz N hN hNon).closure_image_eq A] at hwcl
  obtain ⟨p,hpcl,hpJ⟩ := hwcl
  have hpnot : p ∉ A := by
    intro hpA
    apply hwf.2
    rw [hOpen.interior_eq]
    exact ⟨p,hpA,hpJ⟩
  have hpf : p ∈ frontier A := ⟨hpcl,fun h => hpnot (interior_subset h)⟩
  have hpG := (actual_plane_face_closure_and_frontier B hc l s z hz N hN hNon c he).2 hpf
  have hpI : p ∈ intrinsicInterior (Q).model := by
    obtain ⟨q,rfl⟩ := hpG
    exact CorePI1.actualCarrierPoint_interior B hc l s z hz N hN hNon q
  have hJI : J p ∈ interior (imageDomain K C) := by
    change p ∈ (J) ⁻¹' interior (imageDomain K C)
    rw [RNRegion.actualFullOrbitMap_preimage_interior B hc l s z hz N hN hNon]
    exact hpI
  have hwC : w ∈ interior C := by
    have hpre : w ∈ OrbitSurface.projection K ⁻¹' interior (imageDomain K C) := by
      change OrbitSurface.projection K w ∈ interior (imageDomain K C)
      rw [←hpJ]
      exact hJI
    rwa [preimage_interior K C (FiniteCut.pieceDomain_invariant l.group F z)] at hpre
  have hwD : w ∈ interior (Q).model.surface.domain := by
    rw [actual_native_domain B hc l s z hz N hN hNon]
    exact hwC
  have hwP : (Q).model.surface.project w = p := by
    apply (actual_full_orbit_isometry B hc l s z hz N hN hNon).injective
    rw [CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon w (interior_subset hwD),hpJ]
  refine ⟨hwD,?_⟩
  change (Q).model.surface.project w ∈ G
  rw [hwP]
  exact hpG

end WP.V5.Stage1.NativeFaceMetric
