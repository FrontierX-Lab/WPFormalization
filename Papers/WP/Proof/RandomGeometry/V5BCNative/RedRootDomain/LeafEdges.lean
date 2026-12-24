import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.RedIncoming

/-! Actual finite-address edge facts for the red-rooted domain adapter.
A real nonroot leaf has no children; no abstract graph decoder occurs. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem nodeDirected_from_leaf (s : Shape) : ∀ (i : LeafNodeIndex s) (w : NodeIndex s) (j k : Fin 3),
    ¬nodeDirected s (embedLeafNode s i) j w k := by
  induction s with
  | nil => intro i w j k; exact nodeDirected_nil _ _ _ _
  | node u l r hl hr =>
    cases u
    intro i w j k
    rcases i with i | i
    · rcases w with w | w | w
      · exact nodeDirected_left_root l r _ _ j k
      · exact fun h => hl i w j k ((nodeDirected_left_left l r _ _ j k).mp h)
      · exact nodeDirected_left_right l r _ _ j k
    · rcases w with w | w | w
      · exact nodeDirected_right_root l r _ _ j k
      · exact nodeDirected_right_left l r _ _ j k
      · exact fun h => hr i w j k ((nodeDirected_right_right l r _ _ j k).mp h)

theorem indexedPaired_has_zero (s : Shape) (v w : VertexIndex s) (j k : Fin 3)
    (hp : indexedPaired s v j w k) : j=0 ∨ k=0 := by
  rcases hp with hp | hp
  · exact Or.inr hp.1
  · exact Or.inl hp.1

theorem indexedPaired_cubic_root_port (s : Shape) (i : CubicIndex s) (j k : Fin 3)
    (hp : indexedPaired s (vertexPartitionEquiv s (Sum.inl i)) j (Sum.inl ()) k) : j=0 := by
  have hp' : indexedPaired s (Sum.inl ()) k (vertexPartitionEquiv s (Sum.inl i)) j := hp.symm
  rw [vertexPartition_cubic,indexedPaired_incoming] at hp'
  exact hp'.2.1

theorem indexedPaired_cubic_nonrootLeaf_port (s : Shape) (i : CubicIndex s) (l : LeafNodeIndex s)
    (j k : Fin 3)
    (hp : indexedPaired s (vertexPartitionEquiv s (Sum.inl i)) j
      (vertexPartitionEquiv s (Sum.inr (Sum.inr l))) k) : j=1 ∨ j=2 := by
  rw [vertexPartition_cubic,vertexPartition_leaf] at hp
  change indexedPaired s (Sum.inr (embedCubicNode s i)) j (Sum.inr (embedLeafNode s l)) k at hp
  rw [indexedPaired_nodes] at hp
  rcases hp with hp | hp
  · rcases hp with ⟨_,b,_,hj⟩
    cases b
    · exact Or.inl hj
    · exact Or.inr hj
  · exact (nodeDirected_from_leaf s l _ _ _ hp).elim

end WP.V5.Brownian.BC.CyclicReroot
