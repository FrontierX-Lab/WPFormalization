import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.All

/-! Literal actual binary-tree parents, attached along the original root side.
No free graph decoder or tree hypothesis is an interface field. -/
noncomputable section
namespace WP.V5.Brownian.BC.ActualParentTree
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot

def liftLeftParent (l r : Shape) : VertexIndex l → VertexIndex (.node () l r) :=
  Sum.elim (fun _ => Sum.inr (Sum.inl ())) (fun i => Sum.inr (Sum.inr (Sum.inl i)))

def liftRightParent (l r : Shape) : VertexIndex r → VertexIndex (.node () l r) :=
  Sum.elim (fun _ => Sum.inr (Sum.inl ())) (fun i => Sum.inr (Sum.inr (Sum.inr i)))

def parentIndex : (s : Shape) → NodeIndex s → VertexIndex s :=
  BinaryTree.rec (fun _ => Sum.inl ())
    (fun _ l r L R => Sum.elim (fun _ => Sum.inl ())
      (Sum.elim (fun i => liftLeftParent l r (L i)) (fun i => liftRightParent l r (R i))))

def parentPort : (s : Shape) → NodeIndex s → Fin 3 :=
  BinaryTree.rec (fun _ => 0)
    (fun _ l r L R => Sum.elim (fun _ => 0)
      (Sum.elim (fun i => Sum.elim (fun _ => 1) (fun _ => L i) (parentIndex l i))
        (fun i => Sum.elim (fun _ => 2) (fun _ => R i) (parentIndex r i))))

theorem parentIndex_root (s : Shape) : parentIndex s (nodeRootIndex s)=Sum.inl () := by
  cases s <;> rfl

theorem parentPort_root (s : Shape) : parentPort s (nodeRootIndex s)=0 := by
  cases s <;> rfl

theorem parentIndex_incoming_iff (s : Shape) : ∀ i : NodeIndex s,
    parentIndex s i=Sum.inl () ↔ i=nodeRootIndex s := by
  induction s with
  | nil => intro i; cases i; exact ⟨fun _ => rfl,fun _ => rfl⟩
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with u | (i | i)
    · cases u; exact ⟨fun _ => rfl,fun _ => rfl⟩
    · change liftLeftParent l r (parentIndex l i)=Sum.inl () ↔ _
      cases h : parentIndex l i <;> simp [liftLeftParent,nodeRootIndex]
    · change liftRightParent l r (parentIndex r i)=Sum.inl () ↔ _
      cases h : parentIndex r i <;> simp [liftRightParent,nodeRootIndex]

/-- The incoming side of each actual nonroot node meets its original parent,
with the exact original port (root0/left1/right2) and child incoming port0. -/
theorem parent_indexedDirected (s : Shape) : ∀ i : NodeIndex s,
    indexedDirected s (parentIndex s i) (parentPort s i) (Sum.inr i) 0 := by
  induction s with
  | nil =>
    intro i
    cases i
    exact (indexedDirected_incoming .nil () 0 () 0).mpr ⟨rfl,rfl,rfl⟩
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with u | (i | i)
    · cases u
      exact (indexedDirected_incoming (.node () l r) () 0 (Sum.inl ()) 0).mpr ⟨rfl,rfl,rfl⟩
    · have hi := hl i
      cases hp : parentIndex l i with
      | inl u =>
        cases u
        have he := (parentIndex_incoming_iff l i).mp hp
        subst i
        change indexedDirected (.node () l r)
          (liftLeftParent l r (parentIndex l (nodeRootIndex l)))
          (Sum.elim (fun _ => 1) (fun _ => parentPort l (nodeRootIndex l)) (parentIndex l (nodeRootIndex l)))
          (Sum.inr (Sum.inr (Sum.inl (nodeRootIndex l)))) 0
        rw [parentIndex_root]
        exact (indexedDirected_nodes _ _ _ _ _).mpr
          ((nodeDirected_root_left l r () (nodeRootIndex l) 1 0).mpr ⟨rfl,rfl,rfl⟩)
      | inr p =>
        rw [hp] at hi
        have hn := (indexedDirected_nodes l p _ i _).mp hi
        change indexedDirected (.node () l r) (liftLeftParent l r (parentIndex l i))
          (Sum.elim (fun _ => 1) (fun _ => parentPort l i) (parentIndex l i))
          (Sum.inr (Sum.inr (Sum.inl i))) 0
        rw [hp]
        exact (indexedDirected_nodes _ _ _ _ _).mpr ((nodeDirected_left_left l r p i _ _).mpr hn)
    · have hi := hr i
      cases hp : parentIndex r i with
      | inl u =>
        cases u
        have he := (parentIndex_incoming_iff r i).mp hp
        subst i
        change indexedDirected (.node () l r)
          (liftRightParent l r (parentIndex r (nodeRootIndex r)))
          (Sum.elim (fun _ => 2) (fun _ => parentPort r (nodeRootIndex r)) (parentIndex r (nodeRootIndex r)))
          (Sum.inr (Sum.inr (Sum.inr (nodeRootIndex r)))) 0
        rw [parentIndex_root]
        exact (indexedDirected_nodes _ _ _ _ _).mpr
          ((nodeDirected_root_right l r () (nodeRootIndex r) 2 0).mpr ⟨rfl,rfl,rfl⟩)
      | inr p =>
        rw [hp] at hi
        have hn := (indexedDirected_nodes r p _ i _).mp hi
        change indexedDirected (.node () l r) (liftRightParent l r (parentIndex r i))
          (Sum.elim (fun _ => 2) (fun _ => parentPort r i) (parentIndex r i))
          (Sum.inr (Sum.inr (Sum.inr i))) 0
        rw [hp]
        exact (indexedDirected_nodes _ _ _ _ _).mpr ((nodeDirected_right_right l r p i _ _).mpr hn)

end WP.V5.Brownian.BC.ActualParentTree
