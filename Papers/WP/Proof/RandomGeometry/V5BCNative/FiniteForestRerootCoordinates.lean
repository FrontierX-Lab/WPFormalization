import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestLeafCycle
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRootedRigidity

/-! Rerooting at any original physical leaf is an explicit angular
coordinate equivalence of unit Jacobian. Its actual port angles and sewn
incidence are carried by the same marked leaf successor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

def afterLeafSuccessorsCoordinates (s : Shape) :
    (n : ℕ) → Coordinates s ≃ᵐ Coordinates (afterLeafSuccessors s n)
  | 0 => MeasurableEquiv.refl _
  | n + 1 => (afterLeafSuccessorsCoordinates s n).trans
      (successorCoordinates (afterLeafSuccessors s n))

theorem afterLeafSuccessorsCoordinates_measurePreserving (s : Shape) (n : ℕ) :
    MeasurePreserving (afterLeafSuccessorsCoordinates s n) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (successorCoordinates_measurePreserving _).comp ih

def afterLeafSuccessorsVertices (s : Shape) :
    (n : ℕ) → VertexIndex s ≃ VertexIndex (afterLeafSuccessors s n)
  | 0 => Equiv.refl _
  | n + 1 => (afterLeafSuccessorsVertices s n).trans
      (successorVertexIndexEquiv (afterLeafSuccessors s n))

def afterLeafSuccessorsPorts (s : Shape) :
    (n : ℕ) → VertexIndex s → Equiv.Perm (Fin 3)
  | 0,_ => Equiv.refl _
  | n + 1,v => (afterLeafSuccessorsPorts s n v).trans
      (successorPortEquiv (afterLeafSuccessors s n) (afterLeafSuccessorsVertices s n v))

theorem afterLeafSuccessorsVertices_leaf (s : Shape) (n : ℕ) (i : LeafIndex s) :
    afterLeafSuccessorsVertices s n (vertexPartitionEquiv s (.inr i)) =
      vertexPartitionEquiv (afterLeafSuccessors s n) (.inr (afterLeafSuccessorsEquiv s n i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change successorVertexIndexEquiv (afterLeafSuccessors s n)
        (afterLeafSuccessorsVertices s n (vertexPartitionEquiv s (.inr i))) = _
    rw [ih,successorVertexIndex_leaf]
    rfl

theorem afterLeafSuccessorsVertices_at_incoming_iff (s : Shape)
    (n : Fin (s.numLeaves + 1)) (i : LeafIndex s) :
    afterLeafSuccessorsVertices s n.val (vertexPartitionEquiv s (.inr i)) = .inl () ↔
      leafOrder s i = n := by
  rw [afterLeafSuccessorsVertices_leaf]
  exact (show vertexPartitionEquiv (afterLeafSuccessors s n.val)
      (.inr (afterLeafSuccessorsEquiv s n.val i)) = .inl () ↔
        afterLeafSuccessorsEquiv s n.val i = .inl () from by
    have hRoot : vertexPartitionEquiv (afterLeafSuccessors s n.val) (.inr (.inl ())) = .inl () :=
      vertexPartition_leaf (afterLeafSuccessors s n.val) (.inl ())
    constructor
    · intro h
      exact Sum.inr.inj ((vertexPartitionEquiv _).injective (h.trans hRoot.symm))
    · intro h
      rw [h,hRoot]).trans
      (afterLeafSuccessors_at_incoming_iff s n i)

theorem successorPort_add_one (s : Shape) (v : VertexIndex s) (j : Fin 3) :
    successorPortEquiv s v (j + 1) = successorPortEquiv s v j + 1 := by
  unfold successorPortEquiv
  split_ifs
  · fin_cases j <;> decide
  · rfl

theorem afterLeafSuccessorsPorts_add_one (s : Shape) (n : ℕ) (v : VertexIndex s) (j : Fin 3) :
    afterLeafSuccessorsPorts s n v (j + 1) = afterLeafSuccessorsPorts s n v j + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let S := afterLeafSuccessors s n
    let V := afterLeafSuccessorsVertices s n v
    let P := afterLeafSuccessorsPorts s n v
    change successorPortEquiv S V (P (j + 1)) = successorPortEquiv S V (P j) + 1
    rw [ih,successorPort_add_one]

theorem afterLeafSuccessors_indexedPaired (s : Shape) (n : ℕ) (v w : VertexIndex s) (j k : Fin 3) :
    indexedPaired (afterLeafSuccessors s n) (afterLeafSuccessorsVertices s n v)
      (afterLeafSuccessorsPorts s n v j) (afterLeafSuccessorsVertices s n w)
      (afterLeafSuccessorsPorts s n w k) ↔ indexedPaired s v j w k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (indexed_successor_Paired (afterLeafSuccessors s n) _ _ _ _).trans ih

theorem afterLeafSuccessors_indexedOpposite (s : Shape) (x : Coordinates s)
    (n : ℕ) (v : VertexIndex s) (j : Fin 3) :
    vertexOpposite (afterLeafSuccessors s n) (afterLeafSuccessorsCoordinates s n x)
      (afterLeafSuccessorsVertices s n v) (afterLeafSuccessorsPorts s n v j) =
        vertexOpposite s x v j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (successorVertex_indexedOpposite (afterLeafSuccessors s n) _ _ _).trans ih

end WP.V5.Brownian.BC.FiniteForestCoding
