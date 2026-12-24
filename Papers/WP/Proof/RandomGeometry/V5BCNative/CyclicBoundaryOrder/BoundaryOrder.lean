import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicInterior.All

/-! Recursive boundary transport through the actual left-path reroot and
its equality with the already fixed planar rank shift. This prepares actual
edge incidence; it does not assume any adjacency or angular-cell theorem. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def swingBoundaryEquiv : (s : Shape) → (a : Shape) →
    LeafNodeIndex s ⊕ LeafNodeIndex a ≃ LeafIndex (swingLeft s a) :=
  BinaryTree.rec (fun _ => Equiv.refl _)
    (fun _ l r L _ a =>
      (Equiv.sumAssoc (LeafNodeIndex l) (LeafNodeIndex r) (LeafNodeIndex a)).trans (L (.node () r a)))

def successorLeafRecursiveEquiv (s : Shape) : LeafIndex s ≃ LeafIndex (successorShape s) :=
  (Equiv.sumComm Unit (LeafNodeIndex s)).trans (swingBoundaryEquiv s .nil)

theorem leafNodeOrder_left_val (l r : Shape) (i : LeafNodeIndex l) :
    (leafNodeOrder (.node () l r) (Sum.inl i)).val = (leafNodeOrder l i).val := rfl

theorem leafNodeOrder_right_val (l r : Shape) (i : LeafNodeIndex r) :
    (leafNodeOrder (.node () l r) (Sum.inr i)).val = l.numLeaves+(leafNodeOrder r i).val := rfl

theorem leafOrder_nonroot_val (s : Shape) (i : LeafNodeIndex s) :
    (leafOrder s (Sum.inr i)).val = 1+(leafNodeOrder s i).val := rfl

theorem swingBoundary_rank (s : Shape) : ∀ (a : Shape) (i : LeafNodeIndex s ⊕ LeafNodeIndex a),
    (leafOrder (swingLeft s a) (swingBoundaryEquiv s a i)).val =
      Sum.elim (fun i => (leafNodeOrder s i).val)
        (fun i => s.numLeaves+(leafNodeOrder a i).val) i := by
  induction s with
  | nil =>
    intro a i
    cases i with
    | inl i => rfl
    | inr i => rfl
  | node u l r hl hr =>
    cases u
    intro a i
    change (leafOrder (swingLeft l (.node () r a))
      (swingBoundaryEquiv l (.node () r a)
        (Equiv.sumAssoc (LeafNodeIndex l) (LeafNodeIndex r) (LeafNodeIndex a) i))).val = _
    refine (hl (.node () r a)
      (Equiv.sumAssoc (LeafNodeIndex l) (LeafNodeIndex r) (LeafNodeIndex a) i)).trans ?_
    rcases i with (i | i) | i
    · rfl
    · rfl
    · change l.numLeaves+(r.numLeaves+(leafNodeOrder a i).val) =
        (l.numLeaves+r.numLeaves)+(leafNodeOrder a i).val
      omega

theorem successorLeafRecursive_incoming_rank (s : Shape) (u : Unit) :
    (leafOrder (successorShape s) (successorLeafRecursiveEquiv s (Sum.inl u))).val = s.numLeaves := by
  have h := swingBoundary_rank s .nil (Sum.inr u)
  change (leafOrder (swingLeft s .nil) (swingBoundaryEquiv s .nil (Sum.inr u))).val = s.numLeaves+0 at h
  exact h.trans (Nat.add_zero _)

theorem successorLeafRecursive_nonroot_rank (s : Shape) (i : LeafNodeIndex s) :
    (leafOrder (successorShape s) (successorLeafRecursiveEquiv s (Sum.inr i))).val =
      (leafNodeOrder s i).val :=
  swingBoundary_rank s .nil (Sum.inl i)

end WP.V5.Brownian.BC.CyclicReroot
