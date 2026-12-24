import Papers.WP.Proof.Geometry.ActualRNRegion.InteriorOpen

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNRegion
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)

/-- The original point map restricted to the SAME actual core interior is
open, by the already proved interior homeomorphism and open original image. -/
theorem coreInterior_point_isOpenMap :
    IsOpenMap (fun p : intrinsicInterior (Q).model => (Q).point p.val) := by
  have he : (fun p : intrinsicInterior (Q).model => (Q).point p.val) =
      Subtype.val ∘ CorePI1.actualCoreInteriorHomeomorph B hc l s z hz N hN hNon := rfl
  rw [he]
  exact (Q).image_open.isOpenMap_subtype_val.comp
    (CorePI1.actualCoreInteriorHomeomorph B hc l s z hz N hN hNon).isOpenMap

theorem coreInterior_preimage_nativeRegion
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (fun p : intrinsicInterior (Q).model => (Q).point p.val) ⁻¹' D.region =
      (Subtype.val : intrinsicInterior (Q).model → (Q).model.surface.Point) ⁻¹'
        nativeRegion B hc l s z hz N hN hNon D hD := by
  ext p
  constructor
  · intro hp
    refine ⟨⟨(Q).point p.val, hp⟩, ?_⟩
    apply (Q).interior_injective
      (NeighborhoodCore.neighborhoodPoint_interior B hc l s z hz N hN hNon D hD _) p.property
    exact NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD _
  · rintro ⟨q, hq⟩
    have hh := NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD q
    rw [hq] at hh
    change (Q).point p.val ∈ D.region
    exact hh.symm ▸ q.property

/-- Exact frontier pullback in the actual open core interior. In particular
this concerns frontier of the compact RN image, not frontier of the whole
subtype `univ`. -/
theorem coreInterior_preimage_native_frontier
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (fun p : intrinsicInterior (Q).model => (Q).point p.val) ⁻¹' frontier D.region =
      (Subtype.val : intrinsicInterior (Q).model → (Q).model.surface.Point) ⁻¹'
        frontier (nativeRegion B hc l s z hz N hN hNon D hD) := by
  rw [(coreInterior_point_isOpenMap B hc l s z hz N hN hNon).preimage_frontier_eq_frontier_preimage
    ((CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon).continuous.comp continuous_subtype_val)]
  rw [coreInterior_preimage_nativeRegion B hc l s z hz N hN hNon D hD]
  rw [← (actual_intrinsicInterior_isOpen B hc l s z hz N hN hNon).isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val]

/-- Physical original frontier of the RN equals the projected frontier of
its SAME compact native image, including all original boundary cycles. -/
theorem nativeRegion_frontier_ambient
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (Q).point '' frontier (nativeRegion B hc l s z hz N hN hNon D hD) = frontier D.region := by
  have hclosed := (nativeRegion_compact B hc l s z hz N hN hNon D hD).isClosed
  have hfront : frontier (nativeRegion B hc l s z hz N hN hNon D hD) ⊆
      nativeRegion B hc l s z hz N hN hNon D hD :=
    frontier_subset_closure.trans_eq hclosed.closure_eq
  have hdict := coreInterior_preimage_native_frontier B hc l s z hz N hN hNon D hD
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hI := nativeRegion_subset_interior B hc l s z hz N hN hNon D hD (hfront hq)
    have hh : (⟨q, hI⟩ : intrinsicInterior (Q).model) ∈
        (Subtype.val : intrinsicInterior (Q).model → (Q).model.surface.Point) ⁻¹'
          frontier (nativeRegion B hc l s z hz N hN hNon D hD) := hq
    rwa [← hdict] at hh
  · intro hp
    have hpD : p ∈ D.region := (frontier_subset_closure.trans_eq D.compact.isClosed.closure_eq) hp
    let q := NeighborhoodCore.neighborhoodPoint B hc l s z hz N hN hNon D hD ⟨p, hpD⟩
    have hq := NeighborhoodCore.neighborhoodPoint_interior B hc l s z hz N hN hNon D hD ⟨p, hpD⟩
    have he := NeighborhoodCore.neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD ⟨p, hpD⟩
    refine ⟨q, ?_, he⟩
    have hh : (⟨q, hq⟩ : intrinsicInterior (Q).model) ∈
        (fun p : intrinsicInterior (Q).model => (Q).point p.val) ⁻¹' frontier D.region := by
      change (Q).point q ∈ frontier D.region
      rw [he]
      exact hp
    rwa [hdict] at hh

end WP.V5.Stage1.RNRegion
