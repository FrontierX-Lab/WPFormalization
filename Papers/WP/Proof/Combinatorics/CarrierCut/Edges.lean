import Papers.WP.Proof.Combinatorics.CarrierCut.Counts

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.CarrierCut
open WP.External
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

/-- Internal edges include loops at a carrier AND seams between different
carriers. Both have two distinguished slots and one actual edge. -/
lemma internal_edge_count_le (U : Finset (Fin D.components)) : (D.internalEdges U).card ≤ r := by
  classical
  simpa only [Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (D.internalEdges U))

lemma carrierSlots_eq_edges_add_internal (U : Finset (Fin D.components))
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    carrierSlots D U=r+(D.internalEdges U).card := by
  classical
  calc
    _ = ∑ e : Fin r, ((if D.edgeVertex (e,0) ∈ U then 1 else 0)+
        (if D.edgeVertex (e,1) ∈ U then 1 else 0)) := by
      simp only [carrierSlots,Finset.card_eq_sum_ones,Finset.sum_filter,
        Fintype.sum_prod_type,Fin.sum_univ_two]
    _ = ∑ e : Fin r, (1+(if D.edgeVertex (e,0) ∈ U ∧ D.edgeVertex (e,1) ∈ U then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases ha : D.edgeVertex (e,0) ∈ U
      · by_cases hb : D.edgeVertex (e,1) ∈ U <;> simp [ha,hb]
      · have hb := (hCover e).resolve_left ha
        simp [ha,hb]
    _ = _ := by
      have hs : (D.internalEdges U).card=∑ e : Fin r,
          (if D.edgeVertex (e,0) ∈ U ∧ D.edgeVertex (e,1) ∈ U then 1 else 0) := by
        simp only [MulticurveCutData.internalEdges,Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [Finset.sum_add_distrib,hs]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]

lemma actual_edge_count (U : Finset (Fin D.components))
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    r=carrierSlots D U-(D.internalEdges U).card := by
  have h := carrierSlots_eq_edges_add_internal D U hCover
  omega

lemma outside_slots (U : Finset (Fin D.components))
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (∑ v ∈ outsideVertices D U, slotCount D v)=carrierSlots D U-2*(D.internalEdges U).card := by
  have h := sum_partition D U (slotCount D)
  rw [sum_slots D,←carrierSlots_eq_sum D U] at h
  have hk := carrierSlots_eq_edges_add_internal D U hCover
  have hs := internal_edge_count_le D U
  omega

/-- This is exactly the source connectedness guard b+c<=k-sigma+1,
derived from the original actual cut and its edge count. -/
lemma source_connected_guard (U : Finset (Fin D.components))
    (hc : D.ConnectedWithin Finset.univ)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (outsideVertices D U).card+U.card ≤ carrierSlots D U-(D.internalEdges U).card+1 := by
  rw [outside_count,←actual_edge_count D U hCover]
  exact connected_components_le D hc

end WP.V5.Stage1.CarrierCut
