import Papers.WP.Proof.Geometry.ActualRNRegion.RegularClosed
import Papers.WP.Proof.Geometry.ActualRNRegion.OrbitSpace
import Papers.WP.Proof.Geometry.ActualNeighborhoodCoreMap.FundamentalGroup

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

/-- The ACTUAL compact native region inclusion is surjective on pi1 at
EVERY basepoint. This is proved from the original actual neighborhood map
and its genuine region homeomorphism, not supplied as a new hypothesis. -/
theorem nativeRegion_inclusion_pi1_surjective
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (p : nativeRegion B hc l s z hz N hN hNon D hD) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(nativeRegion B hc l s z hz N hN hNon D hD,
        (Q).model.surface.Point)) p) := by
  let E := nativeRegionHomeomorph B hc l s z hz N hN hNon D hD
  let i : C(nativeRegion B hc l s z hz N hN hNon D hD, (Q).model.surface.Point) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hs := NeighborhoodCore.neighborhoodPoint_pi1_surjective B hc l s z hz N hN hNon D hD (E.symm p)
  change Function.Surjective (FundamentalGroup.map (i.comp (⟨E, E.continuous⟩ : C(D.region, _))) (E.symm p)) at hs
  rw [CorePI1.pi1_map_comp] at hs
  have hh : Function.Surjective (FundamentalGroup.map i (E (E.symm p))) := by
    intro a
    obtain ⟨b, hb⟩ := hs a
    exact ⟨FundamentalGroup.map (⟨E, E.continuous⟩ : C(D.region, _)) (E.symm p) b, hb⟩
  have he : E (E.symm p) = p := E.apply_symm_apply p
  rw [he] at hh
  exact hh

end WP.V5.Stage1.RNRegion
