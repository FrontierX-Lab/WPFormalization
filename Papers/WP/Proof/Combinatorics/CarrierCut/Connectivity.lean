import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.CarrierCut
open WP.External WP.RandomGeometry.PlanarCut
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

/-- Forgetting loops and merging parallel edges gives no more edges than the
original actual cut. No separating-edge or tree hypothesis is used. -/
lemma simple_edge_count_le : Nat.card (graph D).edgeSet ≤ r := by
  classical
  have hs : ∀ p : (graph D).edgeSet, ∃ e : Fin r, edgePair D e=p.val := by
    rintro ⟨p,hp⟩
    induction p using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_,e,he|he⟩ := (graph D).mem_edgeSet.mp hp
      all_goals
        refine ⟨e,?_⟩
        rcases he with ⟨rfl,rfl⟩
        first | rfl | exact Sym2.eq_swap
  choose f hf using hs
  have hi : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    rw [←hf p,←hf q,he]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Fintype.card_le_of_injective f hi

lemma connected_components_le (hc : D.ConnectedWithin Finset.univ) : D.components ≤ r+1 := by
  have h := (graph_connected D hc).card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at h
  have he := simple_edge_count_le D
  simpa only [Nat.card_eq_fintype_card] using h.trans (Nat.add_le_add_right he 1)

/-- The original connected-cut Euler identity PROVES nonnegative genus loss.
It is not added as an independent actual-volume/coefficient hypothesis. -/
lemma total_genus_le (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components) : (∑ v, D.genus v) ≤ g := by
  have h := connected_components_le D hc
  omega

lemma selected_genus_le (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components) (U : Finset (Fin D.components)) :
    (∑ v ∈ U, D.genus v) ≤ g := by
  exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (total_genus_le D hc g hEuler)

end WP.V5.Stage1.CarrierCut
