import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobPatchIndices

/-! An explicit partition of the actual finite vertices into cubic vertices
and leaf ports. A patch's counted interior vertices inject into the SAME
geometric vertex carrier; no unrelated finite counting model is substituted. -/
noncomputable section
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def partitionShuffle (A B C D : Type) :
    Unit ⊕ ((A ⊕ B) ⊕ (C ⊕ D)) ≃ (Unit ⊕ (A ⊕ C)) ⊕ (B ⊕ D) where
  toFun := Sum.elim (fun u => Sum.inl (Sum.inl u))
    (Sum.elim
      (Sum.elim (fun a => Sum.inl (Sum.inr (Sum.inl a))) (fun b => Sum.inr (Sum.inl b)))
      (Sum.elim (fun c => Sum.inl (Sum.inr (Sum.inr c))) (fun d => Sum.inr (Sum.inr d))))
  invFun := Sum.elim
    (Sum.elim Sum.inl (Sum.elim (fun a => Sum.inr (Sum.inl (Sum.inl a)))
      (fun c => Sum.inr (Sum.inr (Sum.inl c)))))
    (Sum.elim (fun b => Sum.inr (Sum.inl (Sum.inr b))) (fun d => Sum.inr (Sum.inr (Sum.inr d))))
  left_inv := by intro x; rcases x with _ | ((_ | _) | (_ | _)) <;> rfl
  right_inv := by intro x; rcases x with (_ | (_ | _)) | (_ | _) <;> rfl

def nodePartition : (s : Shape) → NodeIndex s ≃ CubicIndex s ⊕ LeafNodeIndex s :=
  BinaryTree.rec
    {toFun := Sum.inr, invFun := Sum.elim Empty.elim id,
      left_inv := fun _ => rfl,
      right_inv := by intro x; rcases x with x | x; exact Empty.elim x; rfl}
    (fun _ _ _ left right =>
      (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr left right)).trans
        (partitionShuffle _ _ _ _))

def rootPartitionShuffle (C L : Type) : Unit ⊕ (C ⊕ L) ≃ C ⊕ (Unit ⊕ L) where
  toFun := Sum.elim (fun u => Sum.inr (Sum.inl u))
    (Sum.elim Sum.inl (fun l => Sum.inr (Sum.inr l)))
  invFun := Sum.elim (fun c => Sum.inr (Sum.inl c))
    (Sum.elim Sum.inl (fun l => Sum.inr (Sum.inr l)))
  left_inv := by intro x; rcases x with _ | (_ | _) <;> rfl
  right_inv := by intro x; rcases x with _ | (_ | _) <;> rfl

def vertexPartitionEquiv (s : Shape) : CubicIndex s ⊕ LeafIndex s ≃ VertexIndex s :=
  ((Equiv.sumCongr (Equiv.refl Unit) (nodePartition s)).trans
    (rootPartitionShuffle _ _)).symm

instance redPiece_subsingleton (p : PatchShape) : Subsingleton (RedPiece p) := by
  unfold RedPiece
  split_ifs <;> infer_instance

def redPieceLeaf (p : PatchShape) : RedPiece p → LeafIndex p.shape :=
  fun _ => p.redLeaf.getD (Sum.inl ())

def interiorEmbedding (p : PatchShape) : InteriorIndex p ↪ VertexIndex p.shape where
  toFun i := vertexPartitionEquiv p.shape (Sum.map id (redPieceLeaf p) i)
  inj' := by
    intro i j h
    have h := (vertexPartitionEquiv p.shape).injective h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

def IsInterior (p : PatchShape) (v : VertexIndex p.shape) : Prop :=
  v ∈ Set.range (interiorEmbedding p)

/-- The same actual finite geometric vertex represented by a patch interior
index. The black boundary stubs are omitted from this injection. -/
def interiorGeometricVertex (p : PatchShape) (x : Coordinates p.shape) :
    InteriorIndex p ↪ Vertex (.inl ⟨p.shape,x⟩) :=
  (interiorEmbedding p).trans (vertexIndexEquiv ⟨p.shape,x⟩).toEmbedding

theorem actual_interior_vertex_count (p : PatchShape) (x : Coordinates p.shape) :
    Nat.card (Set.range (interiorGeometricVertex p x)) = associatedCount p := by
  rw [Nat.card_congr (Equiv.ofInjective _ (interiorGeometricVertex p x).injective).symm]
  rfl

theorem actual_interior_degree_formula (p : PatchShape) (x : Coordinates p.shape) :
    Nat.card (Set.range (interiorGeometricVertex p x)) =
      totalDegree p - 2 + redBit p := by
  rw [actual_interior_vertex_count, associatedCount_degree_formula]

end WP.V5.Brownian.BC.VertexRoot
