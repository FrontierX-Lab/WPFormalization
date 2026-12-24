import Papers.WP.Proof.Combinatorics.TreeSides.DeletedComponents

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.TreeSides
open Set WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.LeadingCut
variable {n r : ℕ} (D : MulticurveCutData n r)

lemma original_edge_adj (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1) (e : Fin r) :
    (graph D).Adj (D.edgeVertex (e,0)) (D.edgeVertex (e,1)) := by
  have hmem : edgePair D e ∈ (graph D).edgeSet := by
    rw [←originalEdgeEquiv_val D hc hv e]
    exact (originalEdgeEquiv D hc hv e).property
  exact (graph D).mem_edgeSet.mp hmem

lemma original_edge_bridge (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1) (e : Fin r) :
    (graph D).IsBridge (edgePair D e) :=
  (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (tree_of_original_count D hc hv).isAcyclic)
    (original_edge_adj D hc hv e)

/-- The EXACT original crossing-edge set is the singleton original edge.
No parallel-edge or loop deletion is hidden in the proof. -/
lemma deleted_crossing_singleton (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1) (e : Fin r) :
    D.crossingEdges (deletedComponent D e (D.edgeVertex (e,0)))={e} := by
  classical
  let U := deletedComponent D e (D.edgeVertex (e,0))
  have h0 : D.edgeVertex (e,0) ∈ U := deletedComponent_root D e _
  have h1 : D.edgeVertex (e,1) ∉ U := by
    intro hm
    exact original_edge_bridge D hc hv e ((mem_deletedComponent D e _ _).mp hm)
  ext f
  simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  change Xor (D.edgeVertex (f,0)∈U) (D.edgeVertex (f,1)∈U) ↔ f=e
  by_cases hfe : f=e
  · subst f
    simp [h0,h1]
  · have hpair : edgePair D f≠edgePair D e := fun h => hfe (original_edgePair_injective D hc hv h)
    have hd : ((graph D).deleteEdges {edgePair D e}).Adj (D.edgeVertex (f,0)) (D.edgeVertex (f,1)) :=
      SimpleGraph.deleteEdges_adj.mpr ⟨original_edge_adj D hc hv f,by
        simp only [Set.mem_singleton_iff]
        change edgePair D f≠edgePair D e
        exact hpair⟩
    have hiff : D.edgeVertex (f,0)∈U ↔ D.edgeVertex (f,1)∈U := by
      constructor
      · intro h
        exact (mem_deletedComponent D e _ _).mpr (((mem_deletedComponent D e _ _).mp h).trans hd.reachable)
      · intro h
        exact (mem_deletedComponent D e _ _).mpr (((mem_deletedComponent D e _ _).mp h).trans hd.symm.reachable)
    constructor
    · intro hx
      exact False.elim (by unfold Xor at hx;tauto)
    · intro he
      exact False.elim (hfe he)

/-- Actual ordinary IsSide is now PRODUCED from original tree counts. -/
theorem original_edge_side (hc : D.ConnectedWithin Finset.univ) (hv : D.components=r+1) (e : Fin r) :
    D.IsSide e (deletedComponent D e (D.edgeVertex (e,0))) := by
  have hb := original_edge_bridge D hc hv e
  refine ⟨(deletedComponent_connected D e _).1,?_,deleted_crossing_singleton D hc hv e,
    deletedComponent_connected D e _,?_⟩
  · rw [deletedComponent_complement D hc e hb]
    exact (deletedComponent_connected D e _).1
  · rw [deletedComponent_complement D hc e hb]
    exact deletedComponent_connected D e _

lemma side_complement (e : Fin r) (U : Finset (Fin D.components)) (h : D.IsSide e U) :
    D.IsSide e (Finset.univ \ U) := by
  classical
  have hdouble : Finset.univ \ (Finset.univ \ U)=U := by ext v;simp
  have hcross : D.crossingEdges (Finset.univ \ U)=D.crossingEdges U := by
    ext f
    simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_sdiff,true_and]
    unfold Xor
    tauto
  exact ⟨h.2.1,by simpa only [hdouble] using h.1,hcross.trans h.2.2.1,h.2.2.2.2,
    by simpa only [hdouble] using h.2.2.2.1⟩

end WP.V5.Stage1.TreeSides
