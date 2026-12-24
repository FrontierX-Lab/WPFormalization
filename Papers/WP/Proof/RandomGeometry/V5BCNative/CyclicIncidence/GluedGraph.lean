import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.RecursiveVertices

/-! The exact unrooted graph formed by splicing the two incoming root
edges. The nil accumulator is the original incoming leaf. All adjacency
is the finite-address pullback of actual Paired proved earlier. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

@[simp] theorem nodeRootIndex_nil : nodeRootIndex .nil = () := rfl
@[simp] theorem nodeRootIndex_node (l r : Shape) : nodeRootIndex (.node () l r) = Sum.inl () := rfl

def gluedPaired (s a : Shape) (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3)
    (w : NodeIndex s ⊕ NodeIndex a) (k : Fin 3) : Prop :=
  match v,w with
  | .inl v,.inl w => nodePaired s v j w k
  | .inr v,.inr w => nodePaired a v j w k
  | .inl v,.inr w => v=nodeRootIndex s ∧ w=nodeRootIndex a ∧ j=0 ∧ k=0
  | .inr v,.inl w => v=nodeRootIndex a ∧ w=nodeRootIndex s ∧ j=0 ∧ k=0

@[simp] theorem rotatePort_eq_zero (j : Fin 3) : (finRotate 3).symm j = 0 ↔ j=1 := by
  fin_cases j <;> decide
@[simp] theorem rotatePort_eq_one (j : Fin 3) : (finRotate 3).symm j = 1 ↔ j=2 := by
  fin_cases j <;> decide
@[simp] theorem rotatePort_eq_two (j : Fin 3) : (finRotate 3).symm j = 2 ↔ j=0 := by
  fin_cases j <;> decide
@[simp] theorem portSub_eq_zero (j : Fin 3) : j-1=0 ↔ j=1 := by fin_cases j <;> decide
@[simp] theorem portSub_eq_one (j : Fin 3) : j-1=1 ↔ j=2 := by fin_cases j <;> decide
@[simp] theorem portSub_eq_two (j : Fin 3) : j-1=2 ↔ j=0 := by fin_cases j <;> decide

@[simp] theorem nodeDirected_nil_unit (v w : Unit) (j k : Fin 3) : ¬ nodeDirected .nil v j w k :=
  nodeDirected_nil v w j k

set_option maxHeartbeats 1600000 in
theorem turnNode_gluedPaired_explicit (l r a : Shape)
    (v : (Unit ⊕ (NodeIndex l ⊕ NodeIndex r)) ⊕ NodeIndex a) (j : Fin 3)
    (w : (Unit ⊕ (NodeIndex l ⊕ NodeIndex r)) ⊕ NodeIndex a) (k : Fin 3) :
    gluedPaired l (.node () r a) (turnNode l r a v) (turnNodePort l r a v j)
      (turnNode l r a w) (turnNodePort l r a w k) ↔ gluedPaired (.node () l r) a v j w k := by
  rcases v with (u | (vL | vR)) | vA <;> rcases w with (z | (wL | wR)) | wA
  all_goals try cases u
  all_goals try cases z
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inl ())) ((finRotate 3).symm j)
      (Sum.inr (Sum.inl ())) ((finRotate 3).symm k) ↔
        nodePaired (.node () l r) (Sum.inl ()) j (Sum.inl ()) k
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inl ())) ((finRotate 3).symm j) (Sum.inl wL) k ↔
      nodePaired (.node () l r) (Sum.inl ()) j (Sum.inr (Sum.inl wL)) k
    simp [gluedPaired,nodePaired,and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inl ())) ((finRotate 3).symm j)
      (Sum.inr (Sum.inr (Sum.inl wR))) k ↔
        nodePaired (.node () l r) (Sum.inl ()) j (Sum.inr (Sum.inr wR)) k
    simp [gluedPaired,nodePaired,and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inl ())) ((finRotate 3).symm j)
      (Sum.inr (Sum.inr (Sum.inr wA))) k ↔
        (Sum.inl () : NodeIndex (.node () l r))=nodeRootIndex (.node () l r) ∧
          wA=nodeRootIndex a ∧ j=0 ∧ k=0
    simp [gluedPaired,nodePaired,and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change gluedPaired l (.node () r a) (Sum.inl vL) j (Sum.inr (Sum.inl ())) ((finRotate 3).symm k) ↔
      nodePaired (.node () l r) (Sum.inr (Sum.inl vL)) j (Sum.inl ()) k
    simp [gluedPaired,nodePaired,and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change gluedPaired l (.node () r a) (Sum.inl vL) j (Sum.inl wL) k ↔
      nodePaired (.node () l r) (Sum.inr (Sum.inl vL)) j (Sum.inr (Sum.inl wL)) k
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inl vL) j (Sum.inr (Sum.inr (Sum.inl wR))) k ↔
      nodePaired (.node () l r) (Sum.inr (Sum.inl vL)) j (Sum.inr (Sum.inr wR)) k
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inl vL) j (Sum.inr (Sum.inr (Sum.inr wA))) k ↔
      (Sum.inr (Sum.inl vL) : NodeIndex (.node () l r))=nodeRootIndex (.node () l r) ∧
        wA=nodeRootIndex a ∧ j=0 ∧ k=0
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inl vR))) j
      (Sum.inr (Sum.inl ())) ((finRotate 3).symm k) ↔
        nodePaired (.node () l r) (Sum.inr (Sum.inr vR)) j (Sum.inl ()) k
    simp [gluedPaired,nodePaired,and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inl vR))) j (Sum.inl wL) k ↔
      nodePaired (.node () l r) (Sum.inr (Sum.inr vR)) j (Sum.inr (Sum.inl wL)) k
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inl vR))) j
      (Sum.inr (Sum.inr (Sum.inl wR))) k ↔
        nodePaired (.node () l r) (Sum.inr (Sum.inr vR)) j (Sum.inr (Sum.inr wR)) k
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inl vR))) j
      (Sum.inr (Sum.inr (Sum.inr wA))) k ↔
        (Sum.inr (Sum.inr vR) : NodeIndex (.node () l r))=nodeRootIndex (.node () l r) ∧
          wA=nodeRootIndex a ∧ j=0 ∧ k=0
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inr vA))) j
      (Sum.inr (Sum.inl ())) ((finRotate 3).symm k) ↔
        vA=nodeRootIndex a ∧ (Sum.inl () : NodeIndex (.node () l r))=nodeRootIndex (.node () l r) ∧
          j=0 ∧ k=0
    simp [gluedPaired,nodePaired,and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inr vA))) j (Sum.inl wL) k ↔
      vA=nodeRootIndex a ∧ (Sum.inr (Sum.inl wL) : NodeIndex (.node () l r))=nodeRootIndex (.node () l r) ∧
        j=0 ∧ k=0
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inr vA))) j
      (Sum.inr (Sum.inr (Sum.inl wR))) k ↔
        vA=nodeRootIndex a ∧ (Sum.inr (Sum.inr wR) : NodeIndex (.node () l r))=nodeRootIndex (.node () l r) ∧
          j=0 ∧ k=0
    simp [gluedPaired,nodePaired]
  · change gluedPaired l (.node () r a) (Sum.inr (Sum.inr (Sum.inr vA))) j
      (Sum.inr (Sum.inr (Sum.inr wA))) k ↔ nodePaired a vA j wA k
    simp [gluedPaired,nodePaired]

theorem turnNode_gluedPaired (l r a : Shape)
    (v : NodeIndex (.node () l r) ⊕ NodeIndex a) (j : Fin 3)
    (w : NodeIndex (.node () l r) ⊕ NodeIndex a) (k : Fin 3) :
    gluedPaired l (.node () r a) (turnNode l r a v) (turnNodePort l r a v j)
      (turnNode l r a w) (turnNodePort l r a w k) ↔ gluedPaired (.node () l r) a v j w k :=
  turnNode_gluedPaired_explicit l r a v j w k

theorem gluedPaired_nil (a : Shape) (v : Unit ⊕ NodeIndex a) (j : Fin 3)
    (w : Unit ⊕ NodeIndex a) (k : Fin 3) :
    indexedPaired a (swingNodeEquiv .nil a v) (gluedSourcePort .nil a v j)
      (swingNodeEquiv .nil a w) (gluedSourcePort .nil a w k) ↔ gluedPaired .nil a v j w k := by
  rcases v with u | v <;> rcases w with z | w
  all_goals try cases u
  all_goals try cases z
  · change indexedPaired a (Sum.inl ()) j (Sum.inl ()) k ↔ _
    simp [gluedPaired,indexedPaired,nodePaired,indexedDirected_to_incoming]
  · change indexedPaired a (Sum.inl ()) j (Sum.inr w) k ↔ _
    simp [gluedPaired,indexedPaired,nodePaired,indexedDirected_incoming,indexedDirected_to_incoming,
      and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change indexedPaired a (Sum.inr v) j (Sum.inl ()) k ↔ _
    simp [gluedPaired,indexedPaired,nodePaired,indexedDirected_incoming,indexedDirected_to_incoming,
      and_assoc,and_left_comm,and_comm] <;> intros <;> rfl
  · change indexedPaired a (Sum.inr v) j (Sum.inr w) k ↔ _
    simp [gluedPaired,indexedPaired,nodePaired,indexedDirected_nodes]

theorem swingNode_indexedPaired (s : Shape) : ∀ (a : Shape)
    (v : NodeIndex s ⊕ NodeIndex a) (j : Fin 3) (w : NodeIndex s ⊕ NodeIndex a) (k : Fin 3),
    indexedPaired (swingLeft s a) (swingNodeEquiv s a v) (gluedSourcePort s a v j)
      (swingNodeEquiv s a w) (gluedSourcePort s a w k) ↔ gluedPaired s a v j w k := by
  induction s with
  | nil => exact gluedPaired_nil
  | node u l r hl hr =>
    cases u
    intro a v j w k
    have hv := congrArg (fun e : Equiv.Perm (Fin 3) => e j) (gluedSourcePort_turn l r a v)
    have hw := congrArg (fun e : Equiv.Perm (Fin 3) => e k) (gluedSourcePort_turn l r a w)
    change indexedPaired (swingLeft l (.node () r a))
      (swingNodeEquiv l (.node () r a) (turnNode l r a v)) (gluedSourcePort (.node () l r) a v j)
      (swingNodeEquiv l (.node () r a) (turnNode l r a w)) (gluedSourcePort (.node () l r) a w k) ↔ _
    rw [hv,hw]
    exact (hl (.node () r a) (turnNode l r a v) (turnNodePort l r a v j)
      (turnNode l r a w) (turnNodePort l r a w k)).trans (turnNode_gluedPaired l r a v j w k)

theorem initial_gluedPaired (s : Shape) (v : VertexIndex s) (j : Fin 3) (w : VertexIndex s) (k : Fin 3) :
    gluedPaired s .nil (Equiv.sumComm Unit (NodeIndex s) v) j
      (Equiv.sumComm Unit (NodeIndex s) w) k ↔ indexedPaired s v j w k := by
  rcases v with u | v <;> rcases w with z | w
  all_goals try cases u
  all_goals try cases z
  all_goals simp [gluedPaired,indexedPaired,nodePaired,
    indexedDirected_nodes,indexedDirected_incoming,indexedDirected_to_incoming,
    and_assoc,and_left_comm,and_comm] <;> intros <;> rfl

end WP.V5.Brownian.BC.CyclicReroot
