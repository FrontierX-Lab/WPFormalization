import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.All

/-! Exact optional-red/physical-interior transport on the SAME native
finite vertices. No scalar count or root law replaces the actual embedding. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem isInterior_cubic (p : PatchShape) (i : CubicIndex p.shape) :
    IsInterior p (vertexPartitionEquiv p.shape (Sum.inl i)) :=
  ⟨Sum.inl i,rfl⟩

theorem isInterior_leaf_iff (p : PatchShape) (i : LeafIndex p.shape) :
    IsInterior p (vertexPartitionEquiv p.shape (Sum.inr i)) ↔ p.redLeaf = some i := by
  rcases p with ⟨s,red⟩
  cases red with
  | none =>
    constructor
    · rintro ⟨j,hj⟩
      have he := (vertexPartitionEquiv s).injective hj
      cases j with
      | inl j => cases he
      | inr j => exact Empty.elim j
    · intro h
      cases h
  | some r =>
    constructor
    · rintro ⟨j,hj⟩
      have he := (vertexPartitionEquiv s).injective hj
      cases j with
      | inl j => cases he
      | inr j =>
        change Sum.inr r = Sum.inr i at he
        exact congrArg some (Sum.inr.inj he)
    · intro h
      have hi : r=i := Option.some.inj h
      subst i
      exact ⟨Sum.inr (),rfl⟩

theorem successorVertexIndex_cubic (s : Shape) (i : CubicIndex s) :
    successorVertexIndexEquiv s (vertexPartitionEquiv s (Sum.inl i)) =
      vertexPartitionEquiv (successorShape s) (Sum.inl (successorCubicEquiv s i)) :=
  congrArg (fun z : CubicIndex s ⊕ LeafIndex s => vertexPartitionEquiv (successorShape s)
    ((Equiv.sumCongr (successorCubicEquiv s) (successorLeafEquiv s)) z))
      ((vertexPartitionEquiv s).symm_apply_apply (Sum.inl i))

theorem successorVertexIndex_leaf (s : Shape) (i : LeafIndex s) :
    successorVertexIndexEquiv s (vertexPartitionEquiv s (Sum.inr i)) =
      vertexPartitionEquiv (successorShape s) (Sum.inr (successorLeafEquiv s i)) :=
  congrArg (fun z : CubicIndex s ⊕ LeafIndex s => vertexPartitionEquiv (successorShape s)
    ((Equiv.sumCongr (successorCubicEquiv s) (successorLeafEquiv s)) z))
      ((vertexPartitionEquiv s).symm_apply_apply (Sum.inr i))

theorem successor_IsInterior (p : PatchShape) (v : VertexIndex p.shape) :
    IsInterior (successorPatch p) (successorVertexIndexEquiv p.shape v) ↔ IsInterior p v := by
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv p.shape).surjective v
  cases z with
  | inl i =>
    rw [successorVertexIndex_cubic]
    exact iff_of_true (isInterior_cubic (successorPatch p) (successorCubicEquiv p.shape i))
      (isInterior_cubic p i)
  | inr i =>
    rw [successorVertexIndex_leaf]
    have hopt : (successorPatch p).redLeaf = some (successorLeafEquiv p.shape i) ↔
        p.redLeaf = some i := by
      change p.redLeaf.map (successorLeafEquiv p.shape) = some (successorLeafEquiv p.shape i) ↔
        p.redLeaf = some i
      constructor
      · intro h
        exact (Equiv.optionCongr (successorLeafEquiv p.shape)).injective h
      · intro h
        rw [h]
        rfl
    exact (isInterior_leaf_iff (successorPatch p) (successorLeafEquiv p.shape i)).trans
      (hopt.trans (isInterior_leaf_iff p i).symm)

theorem actual_interior_range_iff (p : PatchShape) (x : Coordinates p.shape) (v : VertexIndex p.shape) :
    vertexIndexEquiv ⟨p.shape,x⟩ v ∈ Set.range (interiorGeometricVertex p x) ↔ IsInterior p v := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(vertexIndexEquiv ⟨p.shape,x⟩).injective hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,congrArg (vertexIndexEquiv ⟨p.shape,x⟩) hi⟩

theorem actual_interior_range_successor (p : PatchShape) (x : Coordinates p.shape) (v : VertexIndex p.shape) :
    vertexIndexEquiv ⟨(successorPatch p).shape,successorCoordinates p.shape x⟩
        (successorVertexIndexEquiv p.shape v) ∈
      Set.range (interiorGeometricVertex (successorPatch p) (successorCoordinates p.shape x)) ↔
        vertexIndexEquiv ⟨p.shape,x⟩ v ∈ Set.range (interiorGeometricVertex p x) :=
  (actual_interior_range_iff (successorPatch p) (successorCoordinates p.shape x)
    (successorVertexIndexEquiv p.shape v)).trans
      ((successor_IsInterior p v).trans (actual_interior_range_iff p x v).symm)

end WP.V5.Brownian.BC.CyclicReroot
