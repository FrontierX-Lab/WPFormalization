import Papers.WP.Proof.Geometry.ActualRNRegion.Inclusion
import Papers.WP.Proof.Geometry.ActualRNRegion.CircleBoundary

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNRegion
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
local notation "H" => actualCoreSpaceHomeomorph B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)

/-- The SAME actual RN region in the literal generic convex-orbit space;
only the actual ULift is removed. -/
def genericRegion (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) : Set (Space K C) :=
  (H) '' nativeRegion B hc l s z hz N hN hNon D hD

theorem genericRegion_compact
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    IsCompact (genericRegion B hc l s z hz N hN hNon D hD) :=
  (nativeRegion_compact B hc l s z hz N hN hNon D hD).image (H).continuous

theorem genericRegion_regular_closed
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    closure (interior (genericRegion B hc l s z hz N hN hNon D hD)) =
      genericRegion B hc l s z hz N hN hNon D hD := by
  rw [genericRegion, ← (H).image_interior, ← (H).image_closure,
    nativeRegion_regular_closed B hc l s z hz N hN hNon D hD]

theorem genericRegion_isPathConnected
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (p : N.support) :
    IsPathConnected (genericRegion B hc l s z hz N hN hNon D hD) :=
  (nativeRegion_isPathConnected B hc l s z hz N hN hNon D hD p).image (H).continuous

theorem genericRegion_subset_interior
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    genericRegion B hc l s z hz N hN hNon D hD ⊆
      (Subtype.val : Space K C → OrbitSurface K) ⁻¹' interior (imageDomain K C) := by
  rintro _ ⟨q, hq, rfl⟩
  have hi := nativeRegion_subset_interior B hc l s z hz N hN hNon D hD hq
  rwa [← actualCoreSpaceHomeomorph_preimage_interior B hc l s z hz N hN hNon] at hi

/-- The normal finite-circle parametrization required by the generic
surface candidate is genuinely constructed on the actual generic region. -/
def genericFiniteCircleFrontierHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (Fin (Fintype.card (D.rotation.BoundaryCycle N)) × LoopCircle) ≃ₜ
      frontier (genericRegion B hc l s z hz N hN hNon D hD) :=
  (finiteCircleFrontierHomeomorph B hc l s z hz N hN hNon D hD).trans
    (((H).isEmbedding.homeomorphImage (frontier (nativeRegion B hc l s z hz N hN hNon D hD))).trans
      (Homeomorph.setCongr ((H).image_frontier (nativeRegion B hc l s z hz N hN hNon D hD))))

/-- Actual inclusion on pi1 in the literal generic orbit space is surjective
at every basepoint, by true transport through the actual ambient homeomorphism. -/
theorem genericRegion_inclusion_pi1_surjective
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (p : genericRegion B hc l s z hz N hN hNon D hD) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(genericRegion B hc l s z hz N hN hNon D hD,
        Space K C)) p) := by
  let R := nativeRegion B hc l s z hz N hN hNon D hD
  let E := (H).isEmbedding.homeomorphImage R
  let iR : C(R, (Q).model.surface.Point) := ⟨Subtype.val, continuous_subtype_val⟩
  let iU : C(genericRegion B hc l s z hz N hN hNon D hD, Space K C) := ⟨Subtype.val, continuous_subtype_val⟩
  let hMap : C((Q).model.surface.Point, Space K C) := ⟨(H), (H).continuous⟩
  have hs : Function.Surjective (FundamentalGroup.map (hMap.comp iR) (E.symm p)) := by
    rw [CorePI1.pi1_map_comp]
    exact (CorePI1.pi1_map_homeomorph_bijective (H) (iR (E.symm p))).surjective.comp
      (nativeRegion_inclusion_pi1_surjective B hc l s z hz N hN hNon D hD (E.symm p))
  change Function.Surjective (FundamentalGroup.map (iU.comp (⟨E, E.continuous⟩ : C(R, _))) (E.symm p)) at hs
  rw [CorePI1.pi1_map_comp] at hs
  have hh : Function.Surjective (FundamentalGroup.map iU (E (E.symm p))) := by
    intro a
    obtain ⟨b, hb⟩ := hs a
    exact ⟨FundamentalGroup.map (⟨E, E.continuous⟩ : C(R, _)) (E.symm p) b, hb⟩
  have he : E (E.symm p) = p := E.apply_symm_apply p
  rw [he] at hh
  exact hh

end WP.V5.Stage1.RNRegion
