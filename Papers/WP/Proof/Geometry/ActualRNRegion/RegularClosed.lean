import Papers.WP.Proof.Geometry.ActualRNRegion.Frontier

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

/-- Regular-closedness is transported through the TRUE open core-interior
point map, without assuming that an arbitrary closed embedding preserves
ambient interiors. -/
theorem nativeRegion_regular_closed
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    closure (interior (nativeRegion B hc l s z hz N hN hNon D hD)) =
      nativeRegion B hc l s z hz N hN hNon D hD := by
  let R := nativeRegion B hc l s z hz N hN hNon D hD
  let j : intrinsicInterior (Q).model → (Q).model.surface.Point := Subtype.val
  let f : intrinsicInterior (Q).model → B.surface.Point := fun p => (Q).point p.val
  have hj := (actual_intrinsicInterior_isOpen B hc l s z hz N hN hNon).isOpenMap_subtype_val
  have hf := coreInterior_point_isOpenMap B hc l s z hz N hN hNon
  have hfc : Continuous f :=
    (CoreLoopPrimitive.coreAmbientMap B hc l s z hz N hN hNon).continuous.comp continuous_subtype_val
  have he : j ⁻¹' closure (interior R) = j ⁻¹' R := by
    rw [hj.preimage_closure_eq_closure_preimage continuous_subtype_val,
      hj.preimage_interior_eq_interior_preimage continuous_subtype_val]
    rw [← coreInterior_preimage_nativeRegion B hc l s z hz N hN hNon D hD]
    rw [← hf.preimage_interior_eq_interior_preimage hfc,
      ← hf.preimage_closure_eq_closure_preimage hfc, D.regular_closed]
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (nativeRegion_compact B hc l s z hz N hN hNon D hD).isClosed
  · intro p hp
    have hI := nativeRegion_subset_interior B hc l s z hz N hN hNon D hD hp
    exact (Set.ext_iff.mp he (⟨p, hI⟩ : intrinsicInterior (Q).model)).mpr hp

end WP.V5.Stage1.RNRegion
