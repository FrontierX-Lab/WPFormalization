import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.NodeClauses

/-! Structural glued-tree vertex transport and coherence with the SAME
previously fixed actual vertex and port maps. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def turnNode (l r a : Shape) :
    NodeIndex (.node () l r) ⊕ NodeIndex a ≃ NodeIndex l ⊕ NodeIndex (.node () r a) where
  toFun := Sum.elim
    (Sum.elim (fun u => Sum.inr (Sum.inl u))
      (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inr (Sum.inl i)))))
    (fun i => Sum.inr (Sum.inr (Sum.inr i)))
  invFun := Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i)))
    (Sum.elim (fun u => Sum.inl (Sum.inl u))
      (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inr i))) Sum.inr))
  left_inv := by intro i; rcases i with (_ | (_ | _)) | _ <;> rfl
  right_inv := by intro i; rcases i with _ | (_ | (_ | _)) <;> rfl

def swingNodeEquiv : (s : Shape) → (a : Shape) →
    NodeIndex s ⊕ NodeIndex a ≃ VertexIndex (swingLeft s a) :=
  BinaryTree.rec (fun _ => Equiv.refl _)
    (fun _ l r L _ a => (turnNode l r a).trans (L (.node () r a)))

def recursiveVertexEquiv (s : Shape) : VertexIndex s ≃ VertexIndex (successorShape s) :=
  (Equiv.sumComm Unit (NodeIndex s)).trans (swingNodeEquiv s .nil)

theorem turnNode_cubic (l r a : Shape) (i : CubicIndex (.node () l r) ⊕ CubicIndex a) :
    turnNode l r a (Sum.map (embedCubicNode (.node () l r)) (embedCubicNode a) i) =
      Sum.map (embedCubicNode l) (embedCubicNode (.node () r a)) (turnCubic l r a i) := by
  rcases i with (_ | (_ | _)) | _ <;> rfl

theorem turnNode_leaf (l r a : Shape) (i : LeafNodeIndex (.node () l r) ⊕ LeafNodeIndex a) :
    turnNode l r a (Sum.map (embedLeafNode (.node () l r)) (embedLeafNode a) i) =
      Sum.map (embedLeafNode l) (embedLeafNode (.node () r a))
        (Equiv.sumAssoc (LeafNodeIndex l) (LeafNodeIndex r) (LeafNodeIndex a) i) := by
  rcases i with (_ | _) | _ <;> rfl

theorem swingNode_cubic (s : Shape) : ∀ (a : Shape) (i : CubicIndex s ⊕ CubicIndex a),
    swingNodeEquiv s a (Sum.map (embedCubicNode s) (embedCubicNode a) i) =
      vertexPartitionEquiv (swingLeft s a) (Sum.inl (swingCubicEquiv s a i)) := by
  induction s with
  | nil =>
    intro a i
    cases i with
    | inl i => exact Empty.elim i
    | inr i => exact (vertexPartition_cubic a i).symm
  | node u l r hl hr =>
    cases u
    intro a i
    change swingNodeEquiv l (.node () r a)
      (turnNode l r a (Sum.map (embedCubicNode (.node () l r)) (embedCubicNode a) i)) = _
    calc
      _ = swingNodeEquiv l (.node () r a)
          (Sum.map (embedCubicNode l) (embedCubicNode (.node () r a)) (turnCubic l r a i)) :=
        congrArg (swingNodeEquiv l (.node () r a)) (turnNode_cubic l r a i)
      _ = _ := hl (.node () r a) (turnCubic l r a i)

theorem swingNode_leaf (s : Shape) : ∀ (a : Shape) (i : LeafNodeIndex s ⊕ LeafNodeIndex a),
    swingNodeEquiv s a (Sum.map (embedLeafNode s) (embedLeafNode a) i) =
      vertexPartitionEquiv (swingLeft s a) (Sum.inr (swingBoundaryEquiv s a i)) := by
  induction s with
  | nil => intro a i; exact (vertexPartition_leaf a i).symm
  | node u l r hl hr =>
    cases u
    intro a i
    change swingNodeEquiv l (.node () r a)
      (turnNode l r a (Sum.map (embedLeafNode (.node () l r)) (embedLeafNode a) i)) = _
    calc
      _ = swingNodeEquiv l (.node () r a)
          (Sum.map (embedLeafNode l) (embedLeafNode (.node () r a))
            (Equiv.sumAssoc (LeafNodeIndex l) (LeafNodeIndex r) (LeafNodeIndex a) i)) :=
        congrArg (swingNodeEquiv l (.node () r a)) (turnNode_leaf l r a i)
      _ = _ := hl (.node () r a)
        (Equiv.sumAssoc (LeafNodeIndex l) (LeafNodeIndex r) (LeafNodeIndex a) i)

theorem recursiveVertex_eq_fixed (s : Shape) : recursiveVertexEquiv s = successorVertexIndexEquiv s := by
  apply Equiv.ext
  intro v
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv s).surjective v
  cases z with
  | inl i =>
    calc
      _ = recursiveVertexEquiv s (Sum.inr (embedCubicNode s i)) :=
        congrArg (recursiveVertexEquiv s) (vertexPartition_cubic s i)
      _ = vertexPartitionEquiv (successorShape s) (Sum.inl (successorCubicEquiv s i)) :=
        swingNode_cubic s .nil (Sum.inl i)
      _ = _ := (successorVertexIndex_cubic s i).symm
  | inr i =>
    calc
      _ = recursiveVertexEquiv s (embedLeaf s i) :=
        congrArg (recursiveVertexEquiv s) (vertexPartition_leaf s i)
      _ = vertexPartitionEquiv (successorShape s) (Sum.inr (successorLeafRecursiveEquiv s i)) := by
        cases i with
        | inl u => exact swingNode_leaf s .nil (Sum.inr u)
        | inr i => exact swingNode_leaf s .nil (Sum.inl i)
      _ = vertexPartitionEquiv (successorShape s) (Sum.inr (successorLeafEquiv s i)) :=
        congrArg (fun e : LeafIndex s ≃ LeafIndex (successorShape s) =>
          vertexPartitionEquiv (successorShape s) (Sum.inr (e i))) (successorLeaf_recursive_eq_ordered s)
      _ = _ := (successorVertexIndex_leaf s i).symm

def leftSpineNode : (s : Shape) → NodeIndex s → Bool :=
  BinaryTree.rec (fun _ => false)
    (fun _ _ _ L _ => Sum.elim (fun _ => true) (Sum.elim L (fun _ => false)))

def gluedSourcePort (s a : Shape) : NodeIndex s ⊕ NodeIndex a → Equiv.Perm (Fin 3) :=
  Sum.elim (fun v => if leftSpineNode s v then (finRotate 3).symm else Equiv.refl _)
    (fun _ => Equiv.refl _)

def turnNodePort (l r a : Shape) : NodeIndex (.node () l r) ⊕ NodeIndex a → Equiv.Perm (Fin 3) :=
  Sum.elim (Sum.elim (fun _ => (finRotate 3).symm) (fun _ => Equiv.refl _))
    (fun _ => Equiv.refl _)

theorem gluedSourcePort_turn (l r a : Shape) (v : NodeIndex (.node () l r) ⊕ NodeIndex a) :
    gluedSourcePort (.node () l r) a v =
      (turnNodePort l r a v).trans (gluedSourcePort l (.node () r a) (turnNode l r a v)) := by
  apply Equiv.ext
  intro j
  rcases v with (_ | (_ | _)) | _ <;> rfl

theorem leftSpineNode_cubic (s : Shape) : ∀ i : CubicIndex s,
    leftSpineNode s (embedCubicNode s i) = leftSpineCubic s i := by
  induction s with
  | nil => intro i; exact Empty.elim i
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with _ | (i | i)
    · rfl
    · exact hl i
    · rfl

theorem leftSpineNode_leaf (s : Shape) : ∀ i : LeafNodeIndex s, leftSpineNode s (embedLeafNode s i) = false := by
  induction s with
  | nil => intro i; rfl
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with i | i
    · exact hl i
    · rfl

theorem recursivePort_eq_fixed (s : Shape) (v : VertexIndex s) :
    gluedSourcePort s .nil (Equiv.sumComm Unit (NodeIndex s) v) = successorPortEquiv s v := by
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv s).surjective v
  cases z with
  | inl i =>
    rw [successorPort_cubic,vertexPartition_cubic]
    change (if leftSpineNode s (embedCubicNode s i) then (finRotate 3).symm else Equiv.refl _) = _
    rw [leftSpineNode_cubic]
  | inr i =>
    have hport : successorPortEquiv s (vertexPartitionEquiv s (Sum.inr i)) = Equiv.refl _ := by
      simp only [successorPortEquiv,vertexOnReversedPath,Equiv.symm_apply_apply,Sum.elim_inr,
        Bool.false_eq_true,↓reduceIte]
    rw [hport,vertexPartition_leaf]
    cases i with
    | inl u => rfl
    | inr i =>
      change (if leftSpineNode s (embedLeafNode s i) then (finRotate 3).symm else Equiv.refl _) = _
      rw [leftSpineNode_leaf]
      rfl

end WP.V5.Brownian.BC.CyclicReroot
