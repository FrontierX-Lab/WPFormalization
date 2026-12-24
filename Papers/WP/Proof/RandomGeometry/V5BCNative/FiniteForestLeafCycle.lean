import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlots.RedRank

/-! The original cyclic rerooting runs through each actual leaf precisely
once over one period, even when angle arrays or rooted shapes repeat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

def afterLeafSuccessors (s : Shape) : ℕ → Shape
  | 0 => s
  | n + 1 => successorShape (afterLeafSuccessors s n)

theorem afterLeafSuccessors_eq_iterate (s : Shape) (n : ℕ) :
    afterLeafSuccessors s n = (successorShape^[n]) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg successorShape ih

theorem afterLeafSuccessors_numLeaves (s : Shape) (n : ℕ) :
    (afterLeafSuccessors s n).numLeaves = s.numLeaves := by
  induction n with
  | zero => rfl
  | succ n ih => exact (successor_numLeaves _).trans ih

def afterLeafSuccessorsEquiv (s : Shape) :
    (n : ℕ) → LeafIndex s ≃ LeafIndex (afterLeafSuccessors s n)
  | 0 => Equiv.refl _
  | n + 1 => (afterLeafSuccessorsEquiv s n).trans (successorLeafEquiv (afterLeafSuccessors s n))

private theorem afterLeafSuccessors_rank (s : Shape) (i : LeafIndex s) (n j : ℕ)
    (h : n + j < s.numLeaves + 1) :
    (leafOrder (afterLeafSuccessors s n) (afterLeafSuccessorsEquiv s n i)).val = j ↔
      (leafOrder s i).val = n + j := by
  induction n generalizing j with
  | zero => simp [afterLeafSuccessors,afterLeafSuccessorsEquiv]
  | succ n ih =>
    let t := afterLeafSuccessors s n
    let v := afterLeafSuccessorsEquiv s n i
    change (leafOrder (successorShape t) (successorLeafEquiv t v)).val = j ↔ _
    rw [successorLeafOrdered_rank]
    have hLeaves := afterLeafSuccessors_numLeaves s n
    have hj : j < t.numLeaves := by
      change (afterLeafSuccessors s n).numLeaves = s.numLeaves at hLeaves
      change j < (afterLeafSuccessors s n).numLeaves
      omega
    rw [RedSlots.inverseRotate_val_eq_iff t.numLeaves j _ hj]
    have h' : n + (j + 1) < s.numLeaves + 1 := by omega
    exact (ih (j + 1) h').trans (by rw [show n + (j + 1) = n.succ + j by omega])

/-- The unique actual boundary slot brought to the incoming position by
the indicated cyclic step has that exact old boundary rank. -/
theorem afterLeafSuccessors_at_incoming_iff (s : Shape) (n : Fin (s.numLeaves + 1))
    (i : LeafIndex s) : afterLeafSuccessorsEquiv s n.val i = .inl () ↔ leafOrder s i = n := by
  constructor
  · intro h
    apply Fin.ext
    apply (afterLeafSuccessors_rank s i n.val 0 (by simpa using n.isLt)).mp
    rw [h,leafOrder_incoming]
  · intro h
    apply (leafOrder (afterLeafSuccessors s n.val)).injective
    apply Fin.ext
    rw [leafOrder_incoming]
    exact (afterLeafSuccessors_rank s i n.val 0 (by simpa using n.isLt)).mpr (by simpa using congrArg Fin.val h)

end WP.V5.Brownian.BC.FiniteForestCoding
