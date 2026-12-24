import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchIndices

/-! Concrete next-boundary-leaf re-root algorithms for the actual binary
shape carrier. These are defined by explicit tree recursors. They do not yet
provide the angular-coordinate, gluing, cyclic-period or Jacobian bridge. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

/-- Descend to the leftmost outgoing leaf, reversing the path and carrying
each right subtree on the left of the accumulated old-root-side tree. -/
def swingLeft : Shape → Shape → Shape :=
  BinaryTree.rec (fun a : Shape => a)
    (fun _ _ r L _ a => L (.node () r a))

/-- The inverse rightmost-leaf operation. -/
def swingRight : Shape → Shape → Shape :=
  BinaryTree.rec (fun a : Shape => a)
    (fun _ l _ _ R a => R (.node () a l))

def fillLeft : Shape → Shape → Shape :=
  BinaryTree.rec (fun a : Shape => a)
    (fun _ _ r L _ a => .node () (L a) r)

def fillRight : Shape → Shape → Shape :=
  BinaryTree.rec (fun a : Shape => a)
    (fun _ l _ _ R a => .node () l (R a))

@[simp] theorem swingLeft_nil (a : Shape) : swingLeft .nil a = a := rfl
@[simp] theorem swingRight_nil (a : Shape) : swingRight .nil a = a := rfl
@[simp] theorem fillLeft_nil (a : Shape) : fillLeft .nil a = a := rfl
@[simp] theorem fillRight_nil (a : Shape) : fillRight .nil a = a := rfl

@[simp] theorem swingLeft_node (l r a : Shape) :
    swingLeft (.node () l r) a = swingLeft l (.node () r a) := rfl
@[simp] theorem swingRight_node (l r a : Shape) :
    swingRight (.node () l r) a = swingRight r (.node () a l) := rfl
@[simp] theorem fillLeft_node (l r a : Shape) :
    fillLeft (.node () l r) a = .node () (fillLeft l a) r := rfl
@[simp] theorem fillRight_node (l r a : Shape) :
    fillRight (.node () l r) a = .node () l (fillRight r a) := rfl

theorem fillLeft_empty (s : Shape) : fillLeft s .nil = s := by
  induction s with
  | nil => rfl
  | node u l r hl hr => cases u; simpa only [fillLeft_node,hl]

theorem fillRight_empty (s : Shape) : fillRight s .nil = s := by
  induction s with
  | nil => rfl
  | node u l r hl hr => cases u; simpa only [fillRight_node,hr]

theorem right_after_left (s : Shape) : ∀ a b : Shape,
    swingRight (swingLeft s a) b = swingRight a (fillLeft s b) := by
  induction s with
  | nil => intro a b; rfl
  | node u l r hl hr =>
    cases u
    intro a b
    rw [swingLeft_node,hl,swingRight_node,fillLeft_node]

theorem left_after_right (s : Shape) : ∀ a b : Shape,
    swingLeft (swingRight s a) b = swingLeft a (fillRight s b) := by
  induction s with
  | nil => intro a b; rfl
  | node u l r hl hr =>
    cases u
    intro a b
    rw [swingRight_node,hr,swingLeft_node,fillRight_node]

def successorShape (s : Shape) : Shape := swingLeft s .nil
def predecessorShape (s : Shape) : Shape := swingRight s .nil

theorem predecessor_successor (s : Shape) : predecessorShape (successorShape s) = s := by
  simp only [predecessorShape,successorShape,right_after_left,swingRight_nil,fillLeft_empty]

theorem successor_predecessor (s : Shape) : successorShape (predecessorShape s) = s := by
  simp only [predecessorShape,successorShape,left_after_right,swingLeft_nil,fillRight_empty]

def successorShapeEquiv : Shape ≃ Shape where
  toFun := successorShape
  invFun := predecessorShape
  left_inv := predecessor_successor
  right_inv := successor_predecessor

theorem swingLeft_numNodes (s : Shape) : ∀ a : Shape,
    (swingLeft s a).numNodes = s.numNodes+a.numNodes := by
  induction s with
  | nil => intro a; simp only [swingLeft_nil,BinaryTree.numNodes,zero_add]
  | node u l r hl hr =>
    cases u
    intro a
    rw [swingLeft_node,hl]
    simp only [BinaryTree.numNodes]
    omega

theorem swingRight_numNodes (s : Shape) : ∀ a : Shape,
    (swingRight s a).numNodes = s.numNodes+a.numNodes := by
  induction s with
  | nil => intro a; simp only [swingRight_nil,BinaryTree.numNodes,zero_add]
  | node u l r hl hr =>
    cases u
    intro a
    rw [swingRight_node,hr]
    simp only [BinaryTree.numNodes]
    omega

theorem successor_numNodes (s : Shape) : (successorShape s).numNodes = s.numNodes := by
  simp only [successorShape,swingLeft_numNodes,BinaryTree.numNodes,add_zero]

theorem successor_numLeaves (s : Shape) : (successorShape s).numLeaves = s.numLeaves := by
  rw [BinaryTree.numLeaves_eq_numNodes_succ,BinaryTree.numLeaves_eq_numNodes_succ,successor_numNodes]

theorem successor_boundary_card (s : Shape) : Nat.card (LeafIndex (successorShape s)) = Nat.card (LeafIndex s) := by
  rw [leafIndex_card,leafIndex_card,successor_numLeaves]

end WP.V5.Brownian.BC.CyclicReroot
