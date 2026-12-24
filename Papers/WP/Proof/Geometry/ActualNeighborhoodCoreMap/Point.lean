import Papers.WP.Proof.Geometry.ActualCorePI1.Surjection
import Papers.WP.Proof.Critical.ShortConfigurationRecordingNeighborhoodCW

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NeighborhoodCore
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)

/-- Literal original graph inclusion into its own actual neighborhood. -/
def graphInclusion : C(N.support, D.region) :=
  setInclusion (D.support_interior.trans interior_subset)

/-- A sufficiently small ACTUAL neighborhood lifts continuously into the
SAME constructed intrinsic core. The map is the genuine interior inverse. -/
def neighborhoodPoint (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    C(D.region, (Q).model.surface.Point) where
  toFun p := ((CorePI1.actualCoreInteriorHomeomorph B hc l s z hz N hN hNon).symm
    ⟨p.val, hD p.property⟩).val
  continuous_toFun := continuous_subtype_val.comp
    ((CorePI1.actualCoreInteriorHomeomorph B hc l s z hz N hN hNon).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))


theorem neighborhoodPoint_interior (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (p : D.region) :
    neighborhoodPoint B hc l s z hz N hN hNon D hD p ∈ intrinsicInterior (Q).model :=
  ((CorePI1.actualCoreInteriorHomeomorph B hc l s z hz N hN hNon).symm
    ⟨p.val, hD p.property⟩).property

theorem neighborhoodPoint_ambient (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model)
    (p : D.region) :
    (Q).point (neighborhoodPoint B hc l s z hz N hN hNon D hD p) = p.val := by
  let E := CorePI1.actualCoreInteriorHomeomorph B hc l s z hz N hN hNon
  let q : (Q).point '' intrinsicInterior (Q).model := ⟨p.val, hD p.property⟩
  have h := CorePI1.actualCoreInteriorHomeomorph_apply B hc l s z hz N hN hNon (E.symm q)
  exact h.symm.trans (congrArg Subtype.val (E.apply_symm_apply q))

/-- Equality of the ACTUAL continuous maps, so the same graph-to-core map
factors through its actual neighborhood without a compatibility premise. -/
theorem neighborhoodPoint_comp_graphInclusion
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (neighborhoodPoint B hc l s z hz N hN hNon D hD).comp (graphInclusion B N D) =
      CorePI1.actualCarrierPoint B hc l s z hz N hN hNon := rfl

end WP.V5.Stage1.NeighborhoodCore
