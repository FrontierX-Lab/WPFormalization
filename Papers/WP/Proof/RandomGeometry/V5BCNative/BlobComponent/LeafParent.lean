import Papers.WP.Proof.RandomGeometry.V5BCNative.BlobComponent.CubicComponent
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Actual degree-one leaf adjacency in the fixed finite binary tree. No
parent map or connectedness condition is supplied as a source field. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem nonroot_leaf_cubic_parent (s : Shape) : s≠.nil → ∀ q : LeafNodeIndex s,
    ∃ i : CubicIndex s, ∃ j : Fin 3,
      nodeDirected s (embedCubicNode s i) j (embedLeafNode s q) 0 := by
  induction s with
  | nil => intro hs; exact (hs rfl).elim
  | node u l r hl hr =>
    cases u
    intro hs q
    rcases q with q | q
    · by_cases hL : l=.nil
      · subst l
        cases q
        exact ⟨Sum.inl (),1,(nodeDirected_root_left _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩
      · obtain ⟨i,j,hij⟩ := hl hL q
        exact ⟨Sum.inr (Sum.inl i),j,(nodeDirected_left_left _ _ _ _ _ _).mpr hij⟩
    · by_cases hR : r=.nil
      · subst r
        cases q
        exact ⟨Sum.inl (),2,(nodeDirected_root_right _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩
      · obtain ⟨i,j,hij⟩ := hr hR q
        exact ⟨Sum.inr (Sum.inr i),j,(nodeDirected_right_right _ _ _ _ _ _).mpr hij⟩

theorem root_cubic_exists (s : Shape) (hs : s≠.nil) :
    ∃ i : CubicIndex s, nodeAddress s (embedCubicNode s i)=[] := by
  cases s with
  | nil => exact (hs rfl).elim
  | node u l r => cases u; exact ⟨Sum.inl (),rfl⟩

theorem actual_leaf_cubic_neighbor (s : Shape) (hs : s≠.nil) (q : LeafIndex s) :
    ∃ i : CubicIndex s, ∃ j : Fin 3,
      indexedPaired s (vertexPartitionEquiv s (Sum.inl i)) j
        (vertexPartitionEquiv s (Sum.inr q)) 0 := by
  cases q with
  | inl u =>
    cases u
    obtain ⟨i,hi⟩ := root_cubic_exists s hs
    refine ⟨i,0,?_⟩
    rw [vertexPartition_cubic,vertexPartition_leaf]
    exact Or.inr ((indexedDirected_incoming s () 0 _ 0).mpr
      ⟨rfl,rfl,(nodeAddress_eq_nil_iff s _).mp hi⟩)
  | inr q =>
    obtain ⟨i,j,hij⟩ := nonroot_leaf_cubic_parent s hs q
    refine ⟨i,j,?_⟩
    rw [vertexPartition_cubic,vertexPartition_leaf]
    exact Or.inl ((indexedDirected_nodes s _ j _ 0).mpr hij)

end WP.V5.Brownian.BC.CyclicReroot
