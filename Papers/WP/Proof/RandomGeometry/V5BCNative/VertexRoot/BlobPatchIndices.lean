import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.FiniteAddressBridge

/-! Actual blob-patch combinatorics. Leaves here are polygon boundary ports;
at most one may be the actual red puncture. Black ports are stubs and are
NOT additional folded hyperbolic triangles or red vertices. -/
noncomputable section
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def LeafNodeIndex : Shape → Type := BinaryTree.rec Unit (fun _ _ _ L R => L ⊕ R)
def CubicIndex : Shape → Type := BinaryTree.rec Empty (fun _ _ _ L R => Unit ⊕ (L ⊕ R))

instance leafNodeIndex_fintype : (s : Shape) → Fintype (LeafNodeIndex s) :=
  BinaryTree.rec (inferInstanceAs (Fintype Unit)) (fun _ l r hL hR => by
    letI := hL; letI := hR
    change Fintype (LeafNodeIndex l ⊕ LeafNodeIndex r)
    infer_instance)
instance cubicIndex_fintype : (s : Shape) → Fintype (CubicIndex s) :=
  BinaryTree.rec (inferInstanceAs (Fintype Empty)) (fun _ l r hL hR => by
    letI := hL; letI := hR
    change Fintype (Unit ⊕ (CubicIndex l ⊕ CubicIndex r))
    infer_instance)

abbrev LeafIndex (s : Shape) := Unit ⊕ LeafNodeIndex s

def embedLeafNode : (s : Shape) → LeafNodeIndex s → NodeIndex s :=
  BinaryTree.rec id (fun _ _ _ left right =>
    Sum.elim (fun i => Sum.inr (Sum.inl (left i))) (fun i => Sum.inr (Sum.inr (right i))))
def embedCubicNode : (s : Shape) → CubicIndex s → NodeIndex s :=
  BinaryTree.rec Empty.elim (fun _ _ _ left right =>
    Sum.elim Sum.inl (Sum.elim
      (fun i => Sum.inr (Sum.inl (left i))) (fun i => Sum.inr (Sum.inr (right i)))))

def embedLeaf (s : Shape) : LeafIndex s → VertexIndex s :=
  Sum.elim Sum.inl (fun i => Sum.inr (embedLeafNode s i))
def embedCubic (s : Shape) : CubicIndex s → VertexIndex s := fun i => Sum.inr (embedCubicNode s i)

theorem leafNodeIndex_card (s : Shape) : Nat.card (LeafNodeIndex s) = s.numLeaves := by
  induction s with
  | nil => simp [LeafNodeIndex, BinaryTree.numLeaves]
  | node u l r hl hr =>
    cases u
    change Nat.card (LeafNodeIndex l ⊕ LeafNodeIndex r) = _
    simp only [Nat.card_sum, hl, hr, BinaryTree.numLeaves]

theorem cubicIndex_card (s : Shape) : Nat.card (CubicIndex s) = s.numNodes := by
  induction s with
  | nil => simp [CubicIndex, BinaryTree.numNodes]
  | node u l r hl hr =>
    cases u
    change Nat.card (Unit ⊕ (CubicIndex l ⊕ CubicIndex r)) = _
    simp only [Nat.card_sum, Nat.card_unique, hl, hr, BinaryTree.numNodes]
    omega

theorem leafIndex_card (s : Shape) : Nat.card (LeafIndex s) = s.numLeaves+1 := by
  rw [Nat.card_sum, Nat.card_unique, leafNodeIndex_card]
  omega

structure PatchShape where
  shape : Shape
  redLeaf : Option (LeafIndex shape)

def redBit (p : PatchShape) : ℕ := if p.redLeaf.isSome then 1 else 0
abbrev BlackPort (p : PatchShape) := {i : LeafIndex p.shape // p.redLeaf ≠ some i}
def blackPorts (p : PatchShape) : ℕ := Nat.card (BlackPort p)
def totalDegree (p : PatchShape) : ℕ := Nat.card (LeafIndex p.shape)

/-- The optional actual red leaf contributes one triangle. Empty black
boundary ports contribute none. -/
def RedPiece (p : PatchShape) : Type := if p.redLeaf.isSome then Unit else Empty
abbrev InteriorIndex (p : PatchShape) := CubicIndex p.shape ⊕ RedPiece p

instance redPiece_fintype (p : PatchShape) : Fintype (RedPiece p) := by
  unfold RedPiece
  split_ifs <;> infer_instance

def associatedCount (p : PatchShape) : ℕ := Nat.card (InteriorIndex p)

theorem redBit_le_one (p : PatchShape) : redBit p ≤ 1 := by unfold redBit; split_ifs <;> omega

theorem redPiece_card (p : PatchShape) : Nat.card (RedPiece p) = redBit p := by
  unfold RedPiece redBit
  split_ifs <;> simp

theorem associatedCount_eq (p : PatchShape) :
    associatedCount p = p.shape.numNodes + redBit p := by
  rw [associatedCount, Nat.card_sum, cubicIndex_card, redPiece_card]

/-- Exactly the finite counting factor of BC (41), obtained from the actual
patch vertices rather than postulated as a root-bias field. Degree includes
the possible red boundary side. -/
theorem associatedCount_degree_formula (p : PatchShape) :
    associatedCount p = totalDegree p - 2 + redBit p := by
  rw [associatedCount_eq, totalDegree, leafIndex_card,
    BinaryTree.numLeaves_eq_numNodes_succ]
  omega

theorem totalDegree_ge_two (p : PatchShape) : 2 ≤ totalDegree p := by
  rw [totalDegree, leafIndex_card]
  have := p.shape.numLeaves_pos
  omega

theorem blackPorts_redBit (p : PatchShape) : blackPorts p + redBit p = totalDegree p := by
  classical
  rcases p with ⟨s,red⟩
  cases red with
  | none => simp [blackPorts, BlackPort, redBit, totalDegree, Nat.card_eq_fintype_card]
  | some r =>
    simp only [blackPorts, BlackPort, redBit, totalDegree, Option.isSome_some,
      ↓reduceIte, ne_eq, Option.some.injEq]
    change Nat.card {i : LeafIndex s // ¬ r = i} + 1 = Nat.card (LeafIndex s)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq', ← Nat.card_eq_fintype_card]
    have hn : 0 < Nat.card (LeafIndex s) := by rw [leafIndex_card]; omega
    omega

theorem blackPorts_pos (p : PatchShape) : 0 < blackPorts p := by
  have := blackPorts_redBit p
  have := totalDegree_ge_two p
  have := redBit_le_one p
  omega

def rootBias (p : PatchShape) : ℝ := (associatedCount p : ℝ) / totalDegree p

theorem rootBias_formula (p : PatchShape) :
    rootBias p = ((totalDegree p : ℝ) - 2 + redBit p) / totalDegree p := by
  rw [rootBias, associatedCount_degree_formula]
  have hd := totalDegree_ge_two p
  norm_cast

theorem rootBias_bounds (p : PatchShape) : 0 ≤ rootBias p ∧ rootBias p ≤ 1 := by
  have hdeg : (0 : ℝ) < totalDegree p := by exact_mod_cast (by have := totalDegree_ge_two p; omega : 0 < totalDegree p)
  have hcount : associatedCount p ≤ totalDegree p := by
    rw [associatedCount_degree_formula]
    have := totalDegree_ge_two p
    have := redBit_le_one p
    omega
  constructor
  · exact div_nonneg (by positivity) hdeg.le
  · apply (div_le_one hdeg).mpr
    exact_mod_cast hcount

end WP.V5.Brownian.BC.VertexRoot
