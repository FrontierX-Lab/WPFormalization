import Papers.WP.Proof.Combinatorics.RootedProfile.Classified
import Papers.WP.Proof.Coefficients.ClassifiedWeight.CompactPower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.ProfilePower
open WP.External WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.GraphLabels WP.V5.Stage1.ActualBoundaryGraph
variable {r q u0 v0 w : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q))
  (e : Fin (Finset.univ\U).card ≃ Fin (u0+v0+w))

include e in
lemma source_component_count : (u0+v0+w)+U.card=q := by
  have he : (Finset.univ\U).card=u0+v0+w := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have hp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  simp only [Finset.card_univ,Fintype.card_fin] at hp
  omega

lemma degree_eq_slotCount (i : Fin q) : S.degree i=slotCount S.emptyCuspData i := by
  simp only [CutSkeleton.degree,CutGraphData.degree,slotCount,Fintype.card_subtype]

include e in
/-- Literal source deficit on the original connected multigraph, including
cross-root seams. No extra outside-genus≤g assumption is supplied. -/
lemma source_genusDeficit (h : Fin q → ℕ)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U) :
    genusDeficit r q U h=fixedGraphGenusDeficit (∑ i∈U, h i)
      (carrierSlots S.emptyCuspData U) (S.emptyCuspData.internalEdges U).card (u0+v0+w) U.card := by
  have hk := carrierSlots_eq_edges_add_internal S.emptyCuspData U hCover
  have hq := source_component_count U e
  unfold genusDeficit fixedGraphGenusDeficit
  omega

include e in
lemma source_connected (hS : S.Connected)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U) :
    u0+v0+w+U.card≤carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card+1 := by
  have hq := source_component_count U e
  have hc := connected_components_le S.emptyCuspData hS
  change q≤r+1 at hc
  have hr := actual_edge_count S.emptyCuspData U hCover
  omega

/-- Source cap degrees one/two and all remaining actual original physical
outside slots give the exact k/2sigma degree budget. -/
lemma source_slots
    (hCaps : capDegreesOf S U e=capDegrees u0 v0)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U) :
    (∑ i, stableDegreesOf S U e i)+u0+2*v0+2*(S.emptyCuspData.internalEdges U).card=
      carrierSlots S.emptyCuspData U := by
  have hp : (∑ i, capDegreesOf S U e i)+(∑ i, stableDegreesOf S U e i)=∑ j, orderedDegrees S U e j := by
    conv_rhs => rw [Fin.sum_univ_add]
    rfl
  rw [hCaps,capDegrees_sum] at hp
  have he : (∑ j, orderedDegrees S U e j)=∑ j, outsideDegrees S U j :=
    Equiv.sum_comp e.symm (outsideDegrees S U)
  have ho : (∑ j, outsideDegrees S U j)=∑ i∈outsideVertices S.emptyCuspData U, slotCount S.emptyCuspData i := by
    change (∑ j, S.degree (outsideEnum U j).val)=_
    rw [sum_outside]
    apply Finset.sum_congr rfl
    intro i _
    exact degree_eq_slotCount S i
  have hs := outside_slots S.emptyCuspData U hCover
  have hk := carrierSlots_eq_edges_add_internal S.emptyCuspData U hCover
  have hsig := internal_edge_count_le S.emptyCuspData U
  omega

end WP.V5.Stage1.ProfilePower
