import Papers.WP.Proof.Combinatorics.CutClassified.Vectors
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapDegrees

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CutClassified
open WP.External WP.V5.Stage1.CarrierCut WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.ActualBoundaryGraph
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

lemma caps_degree (U : Finset (Fin D.components))
    (i : Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card)) :
    slotCount D (capEnumeration D U i).val=
      capDegrees (degreeOneCaps D U).card (degreeTwoCaps D U).card i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [capEnumeration_one]
    simpa only [capDegrees,Fin.append_left] using
      (Finset.mem_filter.mp (CarrierFamily.enumeration D (degreeOneCaps D U) j).property).2.2
  · rw [capEnumeration_two]
    simpa only [capDegrees,Fin.append_right] using
      (Finset.mem_filter.mp (CarrierFamily.enumeration D (degreeTwoCaps D U) j).property).2.2

lemma sorted_degree (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ)
    (i : Fin ((degreeOneCaps D U).card+(degreeTwoCaps D U).card+(stableVertices D U).card)) :
    slotCount D (sortedEnumeration D U hU hc i).val=
      joinedDegrees (capDegrees (degreeOneCaps D U).card (degreeTwoCaps D U).card) (stableDegrees D U) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [sortedEnumeration_cap]
    simpa only [joinedDegrees,Fin.append_left] using caps_degree D U j
  · rw [sortedEnumeration_stable]
    rw [joinedDegrees,Fin.append_right]
    rfl

/-- The complete ACTUAL source classification has exactly the paper's slot
equation, including both sides of each internal root edge or seam. -/
lemma source_slots (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (∑ i, stableDegrees D U i)+(degreeOneCaps D U).card+2*(degreeTwoCaps D U).card+
      2*(D.internalEdges U).card=carrierSlots D U := by
  have hs := sum_sorted D U hU hc (slotCount D)
  simp_rw [sorted_degree D U hU hc] at hs
  rw [Fin.sum_univ_add] at hs
  simp only [joinedDegrees,Fin.append_left,Fin.append_right,capDegrees_sum] at hs
  have hSlots := outside_slots D U hCover
  have hSigma := internal_edge_count_le D U
  have hk := carrierSlots_eq_edges_add_internal D U hCover
  omega

lemma source_connected (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (degreeOneCaps D U).card+(degreeTwoCaps D U).card+(stableVertices D U).card+U.card ≤
      carrierSlots D U-(D.internalEdges U).card+1 := by
  rw [outside_partition_card D U hU hc]
  exact source_connected_guard D U hc hCover

end WP.V5.Stage1.CutClassified
