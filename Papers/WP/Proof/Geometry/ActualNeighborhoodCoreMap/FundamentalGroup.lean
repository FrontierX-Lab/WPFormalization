import Papers.WP.Proof.Geometry.ActualNeighborhoodCoreMap.Point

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

/-- The actual neighborhood-to-core map is surjective on fundamental groups
at each graph basepoint, by the PROVED literal factorization and carrier map. -/
theorem neighborhoodPoint_pi1_surjective_graph_base
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (p : N.support) :
    Function.Surjective (FundamentalGroup.map
      (neighborhoodPoint B hc l s z hz N hN hNon D hD) (graphInclusion B N D p)) := by
  have hs := CorePI1.actualCarrierPoint_pi1_surjective B hc l s z hz N hN hNon p
  rw [← neighborhoodPoint_comp_graphInclusion B hc l s z hz N hN hNon D hD,
    CorePI1.pi1_map_comp] at hs
  intro a
  obtain ⟨b, hb⟩ := hs a
  exact ⟨FundamentalGroup.map (graphInclusion B N D) p b, hb⟩

/-- Literal EVERY-basepoint surjectivity on the SAME actual neighborhood,
including its physical boundary. Its relative deformation gives the actual
basepoint path; no neighborhood path-connectedness field is assumed. -/
theorem neighborhoodPoint_pi1_surjective
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) (p : D.region) :
    Function.Surjective (FundamentalGroup.map
      (neighborhoodPoint B hc l s z hz N hN hNon D hD) p) := by
  obtain ⟨H⟩ := D.deformation
  let q : N.support := D.retract p
  let P : Path p (graphInclusion B N D q) := {
    toFun t := H (t, p)
    continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
    source' := H.apply_zero p
    target' := H.apply_one p }
  exact CorePI1.pi1_map_surjective_of_path
    (neighborhoodPoint B hc l s z hz N hN hNon D hD) P.symm
    (neighborhoodPoint_pi1_surjective_graph_base B hc l s z hz N hN hNon D hD q)

end WP.V5.Stage1.NeighborhoodCore
