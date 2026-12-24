import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.CutBlobs

/-! Fixed, angle-independent finite vertex indices. These are needed for
literal blob angle cells and measurable colour/port marks; their carrier must
not vary with a continuous angle coordinate merely through proof subtypes. -/
noncomputable section
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def NodeIndex : Shape → Type :=
  BinaryTree.rec Unit (fun _ _ _ L R => Unit ⊕ (L ⊕ R))

instance nodeIndex_fintype : (s : Shape) → Fintype (NodeIndex s) :=
  BinaryTree.rec (inferInstanceAs (Fintype Unit)) (fun _ l r hL hR => by
    letI := hL
    letI := hR
    change Fintype (Unit ⊕ (NodeIndex l ⊕ NodeIndex r))
    exact inferInstance)

abbrev VertexIndex (s : Shape) := Unit ⊕ NodeIndex s

def nodeAddress : (s : Shape) → NodeIndex s → List Bool :=
  BinaryTree.rec (fun _ => []) (fun _ _ _ left right =>
    Sum.elim (fun _ => []) (Sum.elim (fun i => false :: left i) (fun i => true :: right i)))

def vertexAddress (s : Shape) : VertexIndex s → Option (List Bool) :=
  Sum.elim (fun _ => none) (fun i => some (nodeAddress s i))

def childShape (right : Bool) : Shape → Option Shape
  | .nil => none
  | .node () l r => some (if right then r else l)

def shapeAfter (s : Shape) (path : List Bool) : Option Shape :=
  path.foldl (fun state b => state.bind (childShape b)) (some s)

def HasAddress (s : Shape) (path : List Bool) : Prop := (shapeAfter s path).isSome

theorem shapeAfter_none (path : List Bool) :
    path.foldl (fun state b => state.bind (childShape b)) none = none := by
  induction path with
  | nil => rfl
  | cons b path ih => exact ih

theorem shapeAfter_node_false (l r : Shape) (path : List Bool) :
    shapeAfter (.node () l r) (false :: path) = shapeAfter l path := rfl
theorem shapeAfter_node_true (l r : Shape) (path : List Bool) :
    shapeAfter (.node () l r) (true :: path) = shapeAfter r path := rfl

theorem nodeAddress_valid (s : Shape) : ∀ i : NodeIndex s, HasAddress s (nodeAddress s i) := by
  induction s with
  | nil => intro i; trivial
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with _ | (i | i)
    · trivial
    · exact hl i
    · exact hr i

theorem nodeAddress_injective (s : Shape) : Function.Injective (nodeAddress s) := by
  induction s with
  | nil => intro i j h; exact @Subsingleton.elim Unit inferInstance i j
  | node u l r hl hr =>
    cases u
    intro i j h
    rcases i with _ | (i | i) <;> rcases j with _ | (j | j)
    all_goals simp only [nodeAddress, Sum.elim_inl, Sum.elim_inr, List.cons.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, true_and] at h
    all_goals first | contradiction | rfl | (congr 2; exact hl h) | (congr 2; exact hr h)

theorem nodeAddress_surjective (s : Shape) : ∀ p : List Bool, HasAddress s p →
    ∃ i : NodeIndex s, nodeAddress s i = p := by
  induction s with
  | nil =>
    intro p h
    cases p with
    | nil => exact ⟨(), rfl⟩
    | cons b p =>
      have hn := shapeAfter_none p
      simp only [HasAddress, shapeAfter, List.foldl_cons, Option.bind_some,
        childShape, hn, Option.isSome_none] at h
      contradiction
  | node u l r hl hr =>
    cases u
    intro p h
    cases p with
    | nil => exact ⟨Sum.inl (), rfl⟩
    | cons b p =>
      cases b
      · obtain ⟨i, hi⟩ := hl p h
        exact ⟨Sum.inr (Sum.inl i), congrArg (List.cons false) hi⟩
      · obtain ⟨i, hi⟩ := hr p h
        exact ⟨Sum.inr (Sum.inr i), congrArg (List.cons true) hi⟩

theorem nodeIndex_card (s : Shape) : Nat.card (NodeIndex s) = s.numNodes + s.numLeaves := by
  induction s with
  | nil => simp [NodeIndex, BinaryTree.numNodes, BinaryTree.numLeaves]
  | node u l r hl hr =>
    cases u
    change Nat.card (Unit ⊕ (NodeIndex l ⊕ NodeIndex r)) = _
    simp only [Nat.card_sum, Nat.card_unique, hl, hr, BinaryTree.numNodes, BinaryTree.numLeaves]
    omega

theorem vertexIndex_card (s : Shape) : Nat.card (VertexIndex s) = 2 * s.numLeaves := by
  rw [Nat.card_sum, Nat.card_unique, nodeIndex_card, BinaryTree.numLeaves_eq_numNodes_succ]
  omega

end WP.V5.Brownian.BC.VertexRoot
