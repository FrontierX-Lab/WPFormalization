import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.LeadingCut
open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.CarrierCut
variable {n r : ℕ} (D : MulticurveCutData n r)

lemma simple_edges_eq_original_count (hc : D.ConnectedWithin Finset.univ)
    (hv : D.components=r+1) : Nat.card (graph D).edgeSet=r := by
  have hlo := (graph_connected D hc).card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hlo
  have hhi := simple_edge_count_le D
  simpa only [Nat.card_eq_fintype_card] using (by omega : Nat.card (graph D).edgeSet=r)

/-- Original connected incidence with edges=vertices−1 is a genuine tree.
No original loop or parallel edge is silently discarded: the next bijection
proves every original edge survives into this simple graph. -/
theorem tree_of_original_count (hc : D.ConnectedWithin Finset.univ)
    (hv : D.components=r+1) : (graph D).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨graph_connected D hc,?_⟩
  rw [simple_edges_eq_original_count D hc hv]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using hv.symm

lemma graph_edge_has_original (p : (graph D).edgeSet) : ∃ e : Fin r, edgePair D e=p.val := by
  rcases p with ⟨p,hp⟩
  induction p using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨_,e,he|he⟩ := (graph D).mem_edgeSet.mp hp
    all_goals
      refine ⟨e,?_⟩
      rcases he with ⟨rfl,rfl⟩
      first | rfl | exact Sym2.eq_swap

def edgeToOriginal (p : (graph D).edgeSet) : Fin r := (graph_edge_has_original D p).choose

lemma edgeToOriginal_spec (p : (graph D).edgeSet) : edgePair D (edgeToOriginal D p)=p.val :=
  (graph_edge_has_original D p).choose_spec

lemma edgeToOriginal_injective : Function.Injective (edgeToOriginal D) := by
  intro p q he
  apply Subtype.ext
  rw [←edgeToOriginal_spec D p,←edgeToOriginal_spec D q,he]

/-- Every original labelled edge corresponds to exactly one tree edge.
This includes a proof that no loop/parallel edge was lost. -/
def originalEdgeEquiv (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1) :
    Fin r ≃ (graph D).edgeSet :=
  (Equiv.ofBijective (edgeToOriginal D) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨edgeToOriginal_injective D,by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      simple_edges_eq_original_count D hc hv⟩)).symm

lemma originalEdgeEquiv_val (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1) (e : Fin r) :
    (originalEdgeEquiv D hc hv e).val=edgePair D e := by
  have h := edgeToOriginal_spec D (originalEdgeEquiv D hc hv e)
  have he : edgeToOriginal D (originalEdgeEquiv D hc hv e)=e :=
    (originalEdgeEquiv D hc hv).symm_apply_apply e
  rw [he] at h
  exact h.symm

theorem original_edgePair_injective (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1) :
    Function.Injective (edgePair D) := by
  intro e f he
  apply (originalEdgeEquiv D hc hv).injective
  apply Subtype.ext
  rw [originalEdgeEquiv_val,originalEdgeEquiv_val,he]

end WP.V5.Stage1.LeadingCut
