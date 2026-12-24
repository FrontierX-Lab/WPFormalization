import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideTree

/-! Each vertex other than the root of a finite tree has a unique parent
determined by the distance to the root. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

variable {V : Type*} {G : SimpleGraph V}

/-- The unique parent is the last step along the actual path
from the root to the current vertex. -/
theorem paired_side_tree_unique_parent (hG : G.IsTree) (r v : V) (hrv : r ≠ v) :
    ∃! u : V, G.Adj v u ∧ G.dist r u < G.dist r v := by
  obtain ⟨p,hPath,hLen⟩ := (hG.connected r v).exists_path_of_dist
  have hNil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hrv
  have hAdj := p.adj_penultimate hNil
  have hPen := SimpleGraph.dist_le p.dropLast
  have hLast := p.length_dropLast_add_one hNil
  refine ⟨p.penultimate,⟨hAdj.symm,by omega⟩,?_⟩
  rintro u ⟨hu,hLess⟩
  obtain ⟨q,hq,hqLen⟩ := (hG.connected r u).exists_path_of_dist
  have hMem : u ∈ p.support := by
    by_contra hNot
    have hIn := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hPath hu.symm hNot
    have hQ := hG.isAcyclic.path_concat hPath hq hu hIn
    rw [hQ,SimpleGraph.Walk.length_concat] at hqLen
    omega
  have hP := hG.isAcyclic.path_concat hq hPath hu.symm hMem
  rw [hP,SimpleGraph.Walk.penultimate_concat]

/-- Every other neighbour lies one step farther away from the same root. -/
theorem paired_side_tree_dist_add_one_of_adj_ne_parent (hG : G.IsTree)
    (r v p u : V) (hrv : r ≠ v) (hp : G.Adj v p ∧ G.dist r p < G.dist r v)
    (hu : G.Adj v u) (hne : u ≠ p) : G.dist r u = G.dist r v + 1 := by
  rcases hG.dist_eq_dist_add_one_of_adj r hu with hLess | hGreater
  · have hParent := (paired_side_tree_unique_parent hG r v hrv).unique
      ⟨hu,by omega⟩ hp
    exact (hne hParent).elim
  · exact hGreater

end WP.V5.Brownian.BC
