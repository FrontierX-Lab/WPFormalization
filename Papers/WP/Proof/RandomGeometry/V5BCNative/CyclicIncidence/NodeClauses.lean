import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.IndexedEdges

/-! Structural clauses of the exact actual finite-address edge relation. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

@[simp] theorem nodeAddress_node_root (l r : Shape) (u : Unit) :
    nodeAddress (.node () l r) (Sum.inl u) = [] := rfl
@[simp] theorem nodeAddress_node_left (l r : Shape) (i : NodeIndex l) :
    nodeAddress (.node () l r) (Sum.inr (Sum.inl i)) = false :: nodeAddress l i := rfl
@[simp] theorem nodeAddress_node_right (l r : Shape) (i : NodeIndex r) :
    nodeAddress (.node () l r) (Sum.inr (Sum.inr i)) = true :: nodeAddress r i := rfl

@[simp] theorem nodeDirected_nil (v w : NodeIndex .nil) (j k : Fin 3) :
    ¬ nodeDirected .nil v j w k := by
  simp [nodeDirected,nodeAddress]

@[simp] theorem nodeDirected_root_root (l r : Shape) (u z : Unit) (j k : Fin 3) :
    ¬ nodeDirected (.node () l r) (Sum.inl u) j (Sum.inl z) k := by
  simp [nodeDirected]

@[simp] theorem nodeDirected_root_left (l r : Shape) (u : Unit) (w : NodeIndex l) (j k : Fin 3) :
    nodeDirected (.node () l r) (Sum.inl u) j (Sum.inr (Sum.inl w)) k ↔
      j=1 ∧ k=0 ∧ w=nodeRootIndex l := by
  simp [nodeDirected,nodeAddress_eq_nil_iff,and_assoc,and_left_comm,and_comm]

@[simp] theorem nodeDirected_root_right (l r : Shape) (u : Unit) (w : NodeIndex r) (j k : Fin 3) :
    nodeDirected (.node () l r) (Sum.inl u) j (Sum.inr (Sum.inr w)) k ↔
      j=2 ∧ k=0 ∧ w=nodeRootIndex r := by
  simp [nodeDirected,nodeAddress_eq_nil_iff,and_assoc,and_left_comm,and_comm]

@[simp] theorem nodeDirected_left_root (l r : Shape) (v : NodeIndex l) (u : Unit) (j k : Fin 3) :
    ¬ nodeDirected (.node () l r) (Sum.inr (Sum.inl v)) j (Sum.inl u) k := by
  simp [nodeDirected]

@[simp] theorem nodeDirected_right_root (l r : Shape) (v : NodeIndex r) (u : Unit) (j k : Fin 3) :
    ¬ nodeDirected (.node () l r) (Sum.inr (Sum.inr v)) j (Sum.inl u) k := by
  simp [nodeDirected]

@[simp] theorem nodeDirected_left_left (l r : Shape) (v w : NodeIndex l) (j k : Fin 3) :
    nodeDirected (.node () l r) (Sum.inr (Sum.inl v)) j (Sum.inr (Sum.inl w)) k ↔
      nodeDirected l v j w k := by
  simp [nodeDirected]

@[simp] theorem nodeDirected_right_right (l r : Shape) (v w : NodeIndex r) (j k : Fin 3) :
    nodeDirected (.node () l r) (Sum.inr (Sum.inr v)) j (Sum.inr (Sum.inr w)) k ↔
      nodeDirected r v j w k := by
  simp [nodeDirected]

@[simp] theorem nodeDirected_left_right (l r : Shape) (v : NodeIndex l) (w : NodeIndex r) (j k : Fin 3) :
    ¬ nodeDirected (.node () l r) (Sum.inr (Sum.inl v)) j (Sum.inr (Sum.inr w)) k := by
  simp [nodeDirected]

@[simp] theorem nodeDirected_right_left (l r : Shape) (v : NodeIndex r) (w : NodeIndex l) (j k : Fin 3) :
    ¬ nodeDirected (.node () l r) (Sum.inr (Sum.inr v)) j (Sum.inr (Sum.inl w)) k := by
  simp [nodeDirected]

@[simp] theorem indexedPaired_incoming (s : Shape) (u : Unit) (w : NodeIndex s) (j k : Fin 3) :
    indexedPaired s (Sum.inl u) j (Sum.inr w) k ↔ j=0 ∧ k=0 ∧ w=nodeRootIndex s := by
  simp [indexedPaired,indexedDirected_incoming,indexedDirected_to_incoming]

@[simp] theorem indexedPaired_nodes (s : Shape) (v w : NodeIndex s) (j k : Fin 3) :
    indexedPaired s (Sum.inr v) j (Sum.inr w) k ↔ nodePaired s v j w k :=
  or_congr (indexedDirected_nodes s v j w k) (indexedDirected_nodes s w k v j)

@[simp] theorem indexedPaired_incoming_incoming (s : Shape) (u z : Unit) (j k : Fin 3) :
    ¬ indexedPaired s (Sum.inl u) j (Sum.inl z) k := by
  simp [indexedPaired,indexedDirected_to_incoming]

end WP.V5.Brownian.BC.CyclicReroot
